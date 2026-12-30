// Lean compiler output
// Module: Lean.Elab.Tactic.Do.VCGen.SuggestInvariant
// Imports: public import Lean.Elab.Tactic.Basic public import Lean.Meta.Tactic.Simp.Types import Lean.Meta.Tactic.Simp.Main import Lean.Elab.Tactic.Do.ProofMode.MGoal import Std.Tactic.Do import Init.Data.Array.Mem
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_collectForwardDeps(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_lastDecl(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkOr(lean_object*, lean_object*);
lean_object* l_Lean_mkAnd(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Meta_mkNone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkSome(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpTheorems___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpCongrTheorems___redArg(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_SimprocsArray_add(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_SavedState_restore___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_evalTacticAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ULift"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "down"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 162, 24, 1, 186, 170, 9, 57)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__1_value),LEAN_SCALAR_PTR_LITERAL(8, 0, 133, 161, 22, 18, 91, 229)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_toAssertion(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "MGoalEntails"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(193, 32, 213, 253, 69, 208, 115, 14)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(203, 9, 83, 52, 40, 85, 31, 178)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SPred"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "entails"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(86, 181, 97, 38, 147, 213, 38, 7)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7_value;
static const lean_array_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_success_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_success_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_notAnInvariantUse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_notAnInvariantUse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_unknownInvariantUse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_unknownInvariantUse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg(lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "snd"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 40, 163, 84, 60, 49, 151, 224)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fst"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 44, 236, 58, 247, 164, 254, 114)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Cursor"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__3_value),LEAN_SCALAR_PTR_LITERAL(171, 26, 51, 126, 183, 221, 138, 175)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 108, 132, 55, 147, 41, 48, 106)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "forall"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 145, 1, 190, 19, 10, 144, 159)}};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "and"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 97, 27, 109, 96, 85, 230, 202)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "or"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(114, 97, 84, 180, 109, 220, 63, 60)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SuccessPoint_clause(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_punit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_punit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_false_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_false_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_true_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_true_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_other_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_other_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ExceptConds"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 224, 84, 66, 133, 22, 35, 247)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(72, 205, 41, 157, 129, 142, 231, 99)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(146, 91, 82, 196, 249, 72, 203, 194)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 224, 84, 66, 133, 22, 35, 247)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 33, 255, 249, 3, 79, 124, 43)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 224, 84, 66, 133, 22, 35, 247)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(240, 66, 120, 132, 230, 141, 174, 69)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(226, 139, 39, 26, 105, 135, 247, 193)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "prefix"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__11_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(230, 205, 224, 142, 140, 162, 83, 182)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 183, 133, 62, 214, 202, 136, 98)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 13, .m_data = "termPost⟨_,,⟩"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 45, 176, 130, 225, 239, 187, 245)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "post⟨"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__4_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__11_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "by"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__14_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__16 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__16_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "anonymousCtor"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__20 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__20_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__20_value),LEAN_SCALAR_PTR_LITERAL(56, 53, 154, 97, 179, 232, 94, 186)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ExceptConds.false"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__23 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__23_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 147, 12, 12, 50, 62, 178, 236)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 174, 198, 53, 67, 44, 24, 11)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__26 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__26_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__26_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__27 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__27_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ExceptConds.true"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__28 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__28_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 147, 12, 12, 50, 62, 178, 236)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(251, 220, 146, 174, 153, 82, 100, 162)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__31 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__31_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__31_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__32 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__32_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letMuts"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 50, 229, 239, 254, 134, 162, 48)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceCtorEq"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 230, 128, 19, 70, 224, 61, 3)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 29, 183, 206, 15, 98, 41)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 155, 133, 242, 71, 132, 191, 97)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__2_value),LEAN_SCALAR_PTR_LITERAL(209, 134, 40, 160, 122, 195, 31, 223)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "term_⇓\?_=>_"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__6_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "⇓\?"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 10, .m_data = "term_⇓_=>_"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⇓"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Invariant.withEarlyReturnNewDo"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "withEarlyReturnNewDo"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "namedArgument"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__5_value),LEAN_SCALAR_PTR_LITERAL(226, 89, 129, 113, 173, 121, 169, 188)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "onReturn"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__8_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 190, 22, 214, 80, 62, 154)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "onContinue"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__15_value),LEAN_SCALAR_PTR_LITERAL(244, 55, 172, 124, 26, 216, 105, 59)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "onExcept"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__18_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__18_value),LEAN_SCALAR_PTR_LITERAL(203, 51, 246, 190, 226, 223, 149, 102)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__21 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__21_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__10_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__21_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__23 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__23_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mleave"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 47, 148, 137, 18, 118, 104, 201)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Expected invariant type, got "};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Invariant"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 189, 77, 192, 11, 129, 81, 25)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3_value;
static const lean_array_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "xs"};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__5_value),LEAN_SCALAR_PTR_LITERAL(152, 88, 60, 86, 131, 35, 117, 108)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__3_value),LEAN_SCALAR_PTR_LITERAL(171, 26, 51, 126, 183, 221, 138, 175)}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7_value;
static const lean_array_object l_Lean_Elab_Tactic_Do_suggestInvariant___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel(lean_object* v_expr_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_7_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2));
v___x_8_ = lean_unsigned_to_nat(2u);
v___x_9_ = l_Lean_Expr_isAppOfArity(v_expr_6_, v___x_7_, v___x_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
v___x_10_ = lean_box(0);
return v___x_10_;
}
else
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_11_ = lean_box(0);
v___x_12_ = l_Lean_Expr_getAppFn(v_expr_6_);
v___x_13_ = l_Lean_Expr_constLevels_x21(v___x_12_);
lean_dec_ref(v___x_12_);
v___x_14_ = lean_unsigned_to_nat(0u);
v___x_15_ = l_List_get_x21Internal___redArg(v___x_11_, v___x_13_, v___x_14_);
lean_dec(v___x_13_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
return v___x_16_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___boxed(lean_object* v_expr_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel(v_expr_17_);
lean_dec_ref(v_expr_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_toAssertion(lean_object* v_lvl_19_, lean_object* v_prop_20_){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_21_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel___closed__2));
v___x_22_ = lean_unsigned_to_nat(2u);
v___x_23_ = l_Lean_Expr_isAppOfArity(v_prop_20_, v___x_21_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; lean_object* v___x_25_; 
lean_inc(v_lvl_19_);
v___x_24_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v_lvl_19_);
v___x_25_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(v_lvl_19_, v___x_24_, v_prop_20_);
return v___x_25_;
}
else
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
lean_dec(v_lvl_19_);
v___x_26_ = lean_unsigned_to_nat(1u);
v___x_27_ = l_Lean_Expr_getAppNumArgs(v_prop_20_);
v___x_28_ = lean_nat_sub(v___x_27_, v___x_26_);
lean_dec(v___x_27_);
v___x_29_ = lean_nat_sub(v___x_28_, v___x_26_);
lean_dec(v___x_28_);
v___x_30_ = l_Lean_Expr_getRevArg_x21(v_prop_20_, v___x_29_);
lean_dec_ref(v_prop_20_);
return v___x_30_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg(lean_object* v_type_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___y_53_; lean_object* v___y_54_; lean_object* v___x_74_; lean_object* v___y_76_; lean_object* v___y_102_; uint8_t v___x_107_; 
v___x_74_ = lean_box(0);
v___x_107_ = l_Lean_Expr_isApp(v_type_49_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; 
v___x_108_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8));
v___y_102_ = v___x_108_;
goto v___jp_101_;
}
else
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = l_Lean_Expr_getAppNumArgs(v_type_49_);
v___x_110_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_109_, v_type_49_);
lean_dec(v___x_109_);
v___y_102_ = v___x_110_;
goto v___jp_101_;
}
v___jp_52_:
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; uint8_t v_tag_60_; 
lean_inc_n(v___y_54_, 2);
v___x_55_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_toAssertion(v___y_54_, v___y_53_);
v___x_56_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_toAssertion(v___y_54_, v_type_49_);
v___x_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_55_);
lean_ctor_set(v___x_57_, 1, v___x_56_);
v___x_58_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_58_, 0, v___y_54_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
v___x_59_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
v_tag_60_ = 0;
struct lean_results_1 _res = {v___x_59_, v_tag_60_};
return _res;
}
v___jp_61_:
{
lean_object* v_lctx_62_; lean_object* v___x_63_; 
v_lctx_62_ = lean_ctor_get(v_a_50_, 2);
v___x_63_ = l_Lean_LocalContext_lastDecl(v_lctx_62_);
if (lean_obj_tag(v___x_63_) == 1)
{
lean_object* v_val_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_val_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_val_64_);
lean_dec_ref_known(v___x_63_, 1);
v___x_65_ = l_Lean_LocalDecl_type(v_val_64_);
lean_dec(v_val_64_);
v___x_66_ = l_Lean_Expr_consumeMData(v___x_65_);
lean_dec_ref(v___x_65_);
v___x_67_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel(v_type_49_);
if (!lean_is_scalar(v___x_67_))
{
lean_object* v_val_71_; 
v_val_71_ = lean_ctor_get(v___x_67_, 0);
lean_inc(v_val_71_);
lean_dec_ref_known(v___x_67_, 1);
v___y_53_ = v___x_66_;
v___y_54_ = v_val_71_;
goto v___jp_52_;
}
else
{
lean_object* v___x_68_; 
v___x_68_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget_getULiftDownLevel(v___x_66_);
if (!lean_is_scalar(v___x_68_))
{
lean_object* v_val_70_; 
v_val_70_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_val_70_);
lean_dec_ref_known(v___x_68_, 1);
v___y_53_ = v___x_66_;
v___y_54_ = v_val_70_;
goto v___jp_52_;
}
else
{
lean_object* v___x_69_; 
v___x_69_ = lean_box(0);
v___y_53_ = v___x_66_;
v___y_54_ = v___x_69_;
goto v___jp_52_;
}
}
}
else
{
lean_object* v___x_72_; uint8_t v_tag_73_; 
lean_dec(v___x_63_);
lean_dec_ref(v_type_49_);
v___x_72_ = lean_box(0);
v_tag_73_ = 0;
struct lean_results_1 _res = {v___x_72_, v_tag_73_};
return _res;
}
}
v___jp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_77_ = lean_unsigned_to_nat(2u);
v___x_78_ = lean_array_get_size(v___y_76_);
v___x_79_ = lean_nat_dec_lt(v___x_77_, v___x_78_);
if (v___x_79_ == 0)
{
lean_dec_ref(v___y_76_);
goto v___jp_61_;
}
else
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v___x_80_ = l_Lean_Expr_getAppFn(v_type_49_);
v___x_81_ = l_Lean_Expr_constLevels_x21(v___x_80_);
lean_dec_ref(v___x_80_);
v___x_82_ = lean_unsigned_to_nat(0u);
v___x_83_ = l_List_get_x21Internal___redArg(v___x_74_, v___x_81_, v___x_82_);
lean_dec(v___x_81_);
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = l_Lean_Expr_getAppNumArgs(v_type_49_);
v___x_86_ = lean_nat_sub(v___x_85_, v___x_84_);
v___x_87_ = lean_nat_sub(v___x_86_, v___x_84_);
lean_dec(v___x_86_);
v___x_88_ = l_Lean_Expr_getRevArg_x21(v_type_49_, v___x_87_);
v___x_89_ = lean_unsigned_to_nat(3u);
v___x_90_ = l_Array_toSubarray___redArg(v___y_76_, v___x_89_, v___x_78_);
v___x_91_ = l_Subarray_copy___redArg(v___x_90_);
lean_inc_ref(v___x_91_);
v___x_92_ = l_Lean_Expr_beta(v___x_88_, v___x_91_);
v___x_93_ = lean_nat_sub(v___x_85_, v___x_77_);
lean_dec(v___x_85_);
v___x_94_ = lean_nat_sub(v___x_93_, v___x_84_);
lean_dec(v___x_93_);
v___x_95_ = l_Lean_Expr_getRevArg_x21(v_type_49_, v___x_94_);
lean_dec_ref(v_type_49_);
v___x_96_ = l_Lean_Expr_beta(v___x_95_, v___x_91_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_92_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_83_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
v___jp_101_:
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__4));
v___x_104_ = l_Lean_Expr_isAppOf(v_type_49_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__7));
v___x_106_ = l_Lean_Expr_isAppOf(v_type_49_, v___x_105_);
if (v___x_106_ == 0)
{
lean_dec_ref(v___y_102_);
goto v___jp_61_;
}
else
{
v___y_76_ = v___y_102_;
goto v___jp_75_;
}
}
else
{
v___y_76_ = v___y_102_;
goto v___jp_75_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___boxed(lean_object* v_type_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg(v_type_111_, v_a_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec_ref(v_a_112_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget(lean_object* v_type_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
return l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg(v_type_115_, v_a_116_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___boxed(lean_object* v_type_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget(v_type_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v_a_127_);
lean_dec_ref(v_a_126_);
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorIdx___impl(lean_object* v_x_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = lean_obj_tag_nat(v_x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorIdx___impl___boxed(lean_object* v_x_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorIdx___impl(v_x_132_);
lean_dec(v_x_132_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(lean_object* v_t_134_, lean_object* v_k_135_){
_start:
{
if (lean_obj_tag(v_t_134_) == 0)
{
lean_object* v_invariantUse_136_; lean_object* v___x_137_; 
v_invariantUse_136_ = lean_ctor_get(v_t_134_, 0);
lean_inc_ref(v_invariantUse_136_);
lean_dec_ref_known(v_t_134_, 1);
v___x_137_ = lean_apply_1(v_k_135_, v_invariantUse_136_);
return v___x_137_;
}
else
{
lean_dec(v_t_134_);
return v_k_135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim(lean_object* v_motive_138_, lean_object* v_ctorIdx_139_, lean_object* v_t_140_, lean_object* v_h_141_, lean_object* v_k_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_140_, v_k_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___boxed(lean_object* v_motive_144_, lean_object* v_ctorIdx_145_, lean_object* v_t_146_, lean_object* v_h_147_, lean_object* v_k_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim(v_motive_144_, v_ctorIdx_145_, v_t_146_, v_h_147_, v_k_148_);
lean_dec(v_ctorIdx_145_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_success_elim___redArg(lean_object* v_t_150_, lean_object* v_success_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_150_, v_success_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_success_elim(lean_object* v_motive_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_success_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_154_, v_success_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_notAnInvariantUse_elim___redArg(lean_object* v_t_158_, lean_object* v_notAnInvariantUse_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_158_, v_notAnInvariantUse_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_notAnInvariantUse_elim(lean_object* v_motive_161_, lean_object* v_t_162_, lean_object* v_h_163_, lean_object* v_notAnInvariantUse_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_162_, v_notAnInvariantUse_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_unknownInvariantUse_elim___redArg(lean_object* v_t_166_, lean_object* v_unknownInvariantUse_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_166_, v_unknownInvariantUse_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_unknownInvariantUse_elim(lean_object* v_motive_169_, lean_object* v_t_170_, lean_object* v_h_171_, lean_object* v_unknownInvariantUse_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ClassifyInvariantUseResult_ctorElim___redArg(v_t_170_, v_unknownInvariantUse_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg(lean_object* v_a_179_){
_start:
{
lean_object* v_fst_180_; lean_object* v_snd_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_206_; 
v_fst_180_ = lean_ctor_get(v_a_179_, 0);
v_snd_181_ = lean_ctor_get(v_a_179_, 1);
v_isSharedCheck_206_ = !lean_is_exclusive(v_a_179_);
if (v_isSharedCheck_206_ == 0)
{
v___x_183_ = v_a_179_;
v_isShared_184_ = v_isSharedCheck_206_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_snd_181_);
lean_inc(v_fst_180_);
lean_dec(v_a_179_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_206_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_185_ = lean_unsigned_to_nat(4u);
v___x_186_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2));
v___x_187_ = l_Lean_Expr_isAppOfArity(v_fst_180_, v___x_186_, v___x_185_);
if (v___x_187_ == 0)
{
lean_object* v___x_189_; 
if (v_isShared_184_ == 0)
{
v___x_189_ = v___x_183_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_fst_180_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_snd_181_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_191_ = lean_unsigned_to_nat(2u);
v___x_192_ = lean_unsigned_to_nat(3u);
v___x_193_ = l_Lean_Expr_getAppNumArgs(v_fst_180_);
v___x_194_ = lean_nat_sub(v___x_193_, v___x_191_);
v___x_195_ = lean_unsigned_to_nat(1u);
v___x_196_ = lean_nat_sub(v___x_194_, v___x_195_);
lean_dec(v___x_194_);
v___x_197_ = l_Lean_Expr_getRevArg_x21(v_fst_180_, v___x_196_);
v___x_198_ = lean_array_push(v_snd_181_, v___x_197_);
v___x_199_ = lean_nat_sub(v___x_193_, v___x_192_);
lean_dec(v___x_193_);
v___x_200_ = lean_nat_sub(v___x_199_, v___x_195_);
lean_dec(v___x_199_);
v___x_201_ = l_Lean_Expr_getRevArg_x21(v_fst_180_, v___x_200_);
lean_dec(v_fst_180_);
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 1, v___x_198_);
lean_ctor_set(v___x_183_, 0, v___x_201_);
v___x_203_ = v___x_183_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_198_);
v___x_203_ = v_reuseFailAlloc_205_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
v_a_179_ = v___x_203_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg(lean_object* v_inv_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_snd_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_254_; 
v_snd_215_ = lean_ctor_get(v_a_214_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v_a_214_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_a_214_, 0);
lean_dec(v_unused_255_);
v___x_217_ = v_a_214_;
v_isShared_218_ = v_isSharedCheck_254_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_snd_215_);
lean_dec(v_a_214_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_254_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v_fst_219_; lean_object* v_snd_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_253_; 
v_fst_219_ = lean_ctor_get(v_snd_215_, 0);
v_snd_220_ = lean_ctor_get(v_snd_215_, 1);
v_isSharedCheck_253_ = !lean_is_exclusive(v_snd_215_);
if (v_isSharedCheck_253_ == 0)
{
v___x_222_ = v_snd_215_;
v_isShared_223_ = v_isSharedCheck_253_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_snd_220_);
lean_inc(v_fst_219_);
lean_dec(v_snd_215_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_253_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_224_ = lean_box(0);
lean_inc(v_inv_213_);
v___x_225_ = l_Lean_mkMVar(v_inv_213_);
v___x_226_ = lean_expr_eqv(v_fst_219_, v___x_225_);
lean_dec_ref(v___x_225_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_227_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1));
v___x_228_ = lean_unsigned_to_nat(4u);
v___x_229_ = l_Lean_Expr_isAppOfArity(v_fst_219_, v___x_227_, v___x_228_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; lean_object* v___x_232_; 
lean_dec(v_inv_213_);
v___x_230_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__2));
if (v_isShared_223_ == 0)
{
v___x_232_ = v___x_222_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_snd_220_);
v___x_232_ = v_reuseFailAlloc_236_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_234_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v___x_232_);
lean_ctor_set(v___x_217_, 0, v___x_230_);
v___x_234_ = v___x_217_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_230_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v___x_232_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_241_; 
v___x_237_ = lean_unsigned_to_nat(1u);
v___x_238_ = lean_nat_add(v_snd_220_, v___x_237_);
lean_dec(v_snd_220_);
v___x_239_ = l_Lean_Expr_getRevArg_x21(v_fst_219_, v___x_237_);
lean_dec(v_fst_219_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v___x_238_);
lean_ctor_set(v___x_222_, 0, v___x_239_);
v___x_241_ = v___x_222_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_238_);
v___x_241_ = v_reuseFailAlloc_246_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v___x_243_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v___x_241_);
lean_ctor_set(v___x_217_, 0, v___x_224_);
v___x_243_ = v___x_217_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v___x_241_);
v___x_243_ = v_reuseFailAlloc_245_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
v_a_214_ = v___x_243_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_248_; 
lean_dec(v_inv_213_);
if (v_isShared_223_ == 0)
{
v___x_248_ = v___x_222_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_snd_220_);
v___x_248_ = v_reuseFailAlloc_252_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_250_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v___x_248_);
lean_ctor_set(v___x_217_, 0, v___x_224_);
v___x_250_ = v___x_217_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v___x_248_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
return v___x_250_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(lean_object* v_assertion_266_, lean_object* v_inv_267_){
_start:
{
lean_object* v_assertion_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v_assertion_268_ = l_Lean_Expr_consumeMData(v_assertion_266_);
v___x_269_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__1));
v___x_270_ = l_Lean_Expr_isAppOf(v_assertion_268_, v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; 
lean_dec_ref(v_assertion_268_);
lean_dec(v_inv_267_);
v___x_271_ = lean_box(1);
return v___x_271_;
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v_head_277_; lean_object* v_conditionIdx_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v_fst_283_; 
v___x_272_ = lean_unsigned_to_nat(2u);
v___x_273_ = l_Lean_Expr_getAppNumArgs(v_assertion_268_);
v___x_274_ = lean_nat_sub(v___x_273_, v___x_272_);
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_sub(v___x_274_, v___x_275_);
lean_dec(v___x_274_);
v_head_277_ = l_Lean_Expr_getRevArg_x21(v_assertion_268_, v___x_276_);
v_conditionIdx_278_ = lean_unsigned_to_nat(0u);
v___x_279_ = lean_box(0);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v_head_277_);
lean_ctor_set(v___x_280_, 1, v_conditionIdx_278_);
v___x_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_279_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg(v_inv_267_, v___x_281_);
v_fst_283_ = lean_ctor_get(v___x_282_, 0);
if (!lean_is_scalar(v_fst_283_))
{
lean_object* v_val_354_; 
lean_inc_ref(v_fst_283_);
lean_dec_ref(v___x_282_);
lean_dec(v___x_273_);
lean_dec_ref(v_assertion_268_);
v_val_354_ = lean_ctor_get(v_fst_283_, 0);
lean_inc(v_val_354_);
lean_dec_ref_known(v_fst_283_, 1);
return v_val_354_;
}
else
{
lean_object* v_snd_284_; lean_object* v_snd_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_352_; 
v_snd_284_ = lean_ctor_get(v___x_282_, 1);
lean_inc(v_snd_284_);
lean_dec_ref(v___x_282_);
v_snd_285_ = lean_ctor_get(v_snd_284_, 1);
v_isSharedCheck_352_ = !lean_is_exclusive(v_snd_284_);
if (v_isSharedCheck_352_ == 0)
{
lean_object* v_unused_353_; 
v_unused_353_ = lean_ctor_get(v_snd_284_, 0);
lean_dec(v_unused_353_);
v___x_287_ = v_snd_284_;
v_isShared_288_ = v_isSharedCheck_352_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_snd_285_);
lean_dec(v_snd_284_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_352_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_289_; lean_object* v___y_291_; uint8_t v___x_349_; 
v___x_289_ = l_Lean_instInhabitedExpr;
v___x_349_ = l_Lean_Expr_isApp(v_assertion_268_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; 
lean_dec(v___x_273_);
lean_dec_ref(v_assertion_268_);
v___x_350_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8));
v___y_291_ = v___x_350_;
goto v___jp_290_;
}
else
{
lean_object* v___x_351_; 
v___x_351_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_273_, v_assertion_268_);
lean_dec_ref(v_assertion_268_);
lean_dec(v___x_273_);
v___y_291_ = v___x_351_;
goto v___jp_290_;
}
v___jp_290_:
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_292_ = lean_array_get_size(v___y_291_);
v___x_293_ = lean_unsigned_to_nat(4u);
v___x_294_ = lean_nat_dec_lt(v___x_292_, v___x_293_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; uint8_t v___x_298_; 
v___x_295_ = lean_unsigned_to_nat(3u);
v___x_296_ = lean_array_get_borrowed(v___x_289_, v___y_291_, v___x_295_);
v___x_297_ = l_Lean_Expr_cleanupAnnotations(v___x_296_);
v___x_298_ = l_Lean_Expr_isApp(v___x_297_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_299_ = lean_box(2);
return v___x_299_;
}
else
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = l_Lean_Expr_appFnCleanup___redArg(v___x_297_);
v___x_301_ = l_Lean_Expr_isApp(v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; 
lean_dec_ref(v___x_300_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_302_ = lean_box(2);
return v___x_302_;
}
else
{
lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_303_ = l_Lean_Expr_appFnCleanup___redArg(v___x_300_);
v___x_304_ = l_Lean_Expr_isApp(v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
lean_dec_ref(v___x_303_);
lean_dec_ref(v___x_300_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_305_ = lean_box(2);
return v___x_305_;
}
else
{
lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_306_ = l_Lean_Expr_appFnCleanup___redArg(v___x_303_);
lean_dec_ref(v___x_303_);
v___x_307_ = l_Lean_Expr_isApp(v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; 
lean_dec_ref(v___x_306_);
lean_dec_ref(v___x_300_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_308_ = lean_box(2);
return v___x_308_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = l_Lean_Expr_appFnCleanup___redArg(v___x_306_);
lean_dec_ref(v___x_306_);
v___x_310_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2));
v___x_311_ = l_Lean_Expr_isConstOf(v___x_309_, v___x_310_);
lean_dec_ref(v___x_309_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; 
lean_dec_ref(v___x_300_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_312_ = lean_box(2);
return v___x_312_;
}
else
{
lean_object* v_arg_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v_arg_313_ = lean_ctor_get(v___x_300_, 1);
lean_inc_ref(v_arg_313_);
lean_dec_ref(v___x_300_);
v___x_314_ = l_Lean_Expr_cleanupAnnotations(v_arg_313_);
lean_dec_ref(v_arg_313_);
v___x_315_ = l_Lean_Expr_isApp(v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; 
lean_dec_ref(v___x_314_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_316_ = lean_box(2);
return v___x_316_;
}
else
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = l_Lean_Expr_appFnCleanup___redArg(v___x_314_);
lean_dec_ref(v___x_314_);
v___x_318_ = l_Lean_Expr_isApp(v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; 
lean_dec_ref(v___x_317_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_319_ = lean_box(2);
return v___x_319_;
}
else
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = l_Lean_Expr_appFnCleanup___redArg(v___x_317_);
v___x_321_ = l_Lean_Expr_isApp(v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; 
lean_dec_ref(v___x_320_);
lean_dec_ref(v___x_317_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_322_ = lean_box(2);
return v___x_322_;
}
else
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = l_Lean_Expr_appFnCleanup___redArg(v___x_320_);
v___x_324_ = l_Lean_Expr_isApp(v___x_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; 
lean_dec_ref(v___x_323_);
lean_dec_ref(v___x_320_);
lean_dec_ref(v___x_317_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_325_ = lean_box(2);
return v___x_325_;
}
else
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = l_Lean_Expr_appFnCleanup___redArg(v___x_323_);
lean_dec_ref(v___x_323_);
v___x_327_ = l_Lean_Expr_isApp(v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; 
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_320_);
lean_dec_ref(v___x_317_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_328_ = lean_box(2);
return v___x_328_;
}
else
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_329_ = l_Lean_Expr_appFnCleanup___redArg(v___x_326_);
lean_dec_ref(v___x_326_);
v___x_330_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___closed__4));
v___x_331_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_330_);
lean_dec_ref(v___x_329_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
lean_dec_ref(v___x_320_);
lean_dec_ref(v___x_317_);
lean_dec_ref(v___x_297_);
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_332_ = lean_box(2);
return v___x_332_;
}
else
{
lean_object* v_arg_333_; lean_object* v_arg_334_; lean_object* v_arg_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v_arg_333_ = lean_ctor_get(v___x_297_, 1);
lean_inc_ref_n(v_arg_333_, 2);
lean_dec_ref(v___x_297_);
v_arg_334_ = lean_ctor_get(v___x_317_, 1);
lean_inc_ref(v_arg_334_);
lean_dec_ref(v___x_317_);
v_arg_335_ = lean_ctor_get(v___x_320_, 1);
lean_inc_ref(v_arg_335_);
lean_dec_ref(v___x_320_);
v___x_336_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8));
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 1, v___x_336_);
lean_ctor_set(v___x_287_, 0, v_arg_333_);
v___x_338_ = v___x_287_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_arg_333_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v___x_336_);
v___x_338_ = v_reuseFailAlloc_347_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; lean_object* v_fst_340_; lean_object* v_snd_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_339_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg(v___x_338_);
v_fst_340_ = lean_ctor_get(v___x_339_, 0);
lean_inc(v_fst_340_);
v_snd_341_ = lean_ctor_get(v___x_339_, 1);
lean_inc(v_snd_341_);
lean_dec_ref(v___x_339_);
v___x_342_ = l_Array_toSubarray___redArg(v___y_291_, v___x_293_, v___x_292_);
v___x_343_ = lean_array_push(v_snd_341_, v_fst_340_);
v___x_344_ = l_Subarray_copy___redArg(v___x_342_);
v___x_345_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_345_, 0, v_snd_285_);
lean_ctor_set(v___x_345_, 1, v_arg_335_);
lean_ctor_set(v___x_345_, 2, v_arg_334_);
lean_ctor_set(v___x_345_, 3, v___x_343_);
lean_ctor_set(v___x_345_, 4, v_arg_333_);
lean_ctor_set(v___x_345_, 5, v___x_344_);
v___x_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
return v___x_346_;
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
lean_object* v___x_348_; 
lean_dec_ref(v___y_291_);
lean_del_object(v___x_287_);
lean_dec(v_snd_285_);
v___x_348_ = lean_box(1);
return v___x_348_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse___boxed(lean_object* v_assertion_355_, lean_object* v_inv_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(v_assertion_355_, v_inv_356_);
lean_dec_ref(v_assertion_355_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0(lean_object* v_inv_358_, lean_object* v_inst_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg(v_inv_358_, v_a_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1(lean_object* v_inst_362_, lean_object* v_a_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg(v_a_363_);
return v___x_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(lean_object* v_e_365_, lean_object* v___y_366_){
_start:
{
uint8_t v___x_368_; 
v___x_368_ = l_Lean_Expr_hasMVar(v_e_365_);
if (v___x_368_ == 0)
{
uint8_t v_tag_369_; 
v_tag_369_ = 0;
struct lean_results_1 _res = {v_e_365_, v_tag_369_};
return _res;
}
else
{
lean_object* v___x_370_; lean_object* v_mctx_371_; lean_object* v___x_372_; lean_object* v_fst_373_; lean_object* v_snd_374_; lean_object* v___x_375_; lean_object* v_cache_376_; lean_object* v_zetaDeltaFVarIds_377_; lean_object* v_postponed_378_; lean_object* v_diag_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_388_; 
v___x_370_ = lean_st_ref_get(v___y_366_);
v_mctx_371_ = lean_ctor_get(v___x_370_, 0);
lean_inc_ref(v_mctx_371_);
lean_dec(v___x_370_);
v___x_372_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_365_, v_mctx_371_);
v_fst_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_fst_373_);
v_snd_374_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_snd_374_);
lean_dec_ref(v___x_372_);
v___x_375_ = lean_st_ref_take(v___y_366_);
v_cache_376_ = lean_ctor_get(v___x_375_, 1);
v_zetaDeltaFVarIds_377_ = lean_ctor_get(v___x_375_, 2);
v_postponed_378_ = lean_ctor_get(v___x_375_, 3);
v_diag_379_ = lean_ctor_get(v___x_375_, 4);
v_isSharedCheck_388_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_388_ == 0)
{
lean_object* v_unused_389_; 
v_unused_389_ = lean_ctor_get(v___x_375_, 0);
lean_dec(v_unused_389_);
v___x_381_ = v___x_375_;
v_isShared_382_ = v_isSharedCheck_388_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_diag_379_);
lean_inc(v_postponed_378_);
lean_inc(v_zetaDeltaFVarIds_377_);
lean_inc(v_cache_376_);
lean_dec(v___x_375_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_388_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_384_; 
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v_snd_374_);
v___x_384_ = v___x_381_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_snd_374_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_cache_376_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_zetaDeltaFVarIds_377_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v_postponed_378_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v_diag_379_);
v___x_384_ = v_reuseFailAlloc_387_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_385_; uint8_t v_tag_386_; 
v___x_385_ = lean_st_ref_put(v___y_366_, v___x_384_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v_fst_373_, v_tag_386_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg___boxed(lean_object* v_e_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(v_e_390_, v___y_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v___y_391_);
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0(lean_object* v_e_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(v_e_394_, v___y_396_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___boxed(lean_object* v_e_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0(v_e_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(lean_object* v_mvarId_409_, lean_object* v_x_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v___y_416_; uint8_t v___y_417_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_409_, v_x_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
uint8_t v_tag_418_; 
v_tag_418_ = 0;
struct lean_results_1 _res = {v___y_416_, v_tag_418_};
return _res;
}
else
{
uint8_t v_tag_419_; 
v_tag_419_ = 1;
struct lean_results_1 _res = {v___y_416_, v_tag_419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg___boxed(lean_object* v_mvarId_420_, lean_object* v_x_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(v_mvarId_420_, v_x_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1(lean_object* v_00_u03b1_428_, lean_object* v_mvarId_429_, lean_object* v_x_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(v_mvarId_429_, v_x_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___boxed(lean_object* v_00_u03b1_438_, lean_object* v_mvarId_439_, lean_object* v_x_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1(v_00_u03b1_438_, v_mvarId_439_, v_x_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2(lean_object* v_inv_464_, lean_object* v_as_465_, size_t v_sz_466_, size_t v_i_467_, lean_object* v_b_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_a_475_; uint8_t v___x_480_; 
v___x_480_ = lean_usize_dec_lt(v_i_467_, v_sz_466_);
if (v___x_480_ == 0)
{
uint8_t v_tag_481_; 
lean_dec(v_inv_464_);
v_tag_481_ = 0;
struct lean_results_1 _res = {v_b_468_, v_tag_481_};
return _res;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v_a_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
lean_dec_ref(v_b_468_);
v___x_482_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__0));
v___x_483_ = l_Lean_instInhabitedExpr;
v_a_484_ = lean_array_uget_borrowed(v_as_465_, v_i_467_);
lean_inc(v_a_484_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_484_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
lean_object* v___y_487_; uint8_t v___y_488_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(v___y_485_, v___y_470_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v___x_489_ = l_Lean_Expr_consumeMData(v___y_487_);
lean_dec(v___y_487_);
v___x_490_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___boxed), 6, 1);
lean_closure_set(v___x_490_, 0, v___x_489_);
lean_inc(v_a_484_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(v_a_484_, v___x_490_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
if (lean_obj_tag(v___y_491_) == 1)
{
lean_object* v_val_493_; lean_object* v_snd_494_; lean_object* v_snd_495_; lean_object* v___x_496_; 
v_val_493_ = lean_ctor_get(v___y_491_, 0);
lean_inc(v_val_493_);
lean_dec_ref_known(v___y_491_, 1);
v_snd_494_ = lean_ctor_get(v_val_493_, 1);
lean_inc(v_snd_494_);
lean_dec(v_val_493_);
v_snd_495_ = lean_ctor_get(v_snd_494_, 1);
lean_inc(v_snd_495_);
lean_dec(v_snd_494_);
lean_inc(v_inv_464_);
v___x_496_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(v_snd_495_, v_inv_464_);
lean_dec(v_snd_495_);
if (!lean_is_scalar(v___x_496_))
{
lean_object* v_invariantUse_497_; lean_object* v_cursorSuffix_498_; lean_object* v_letMuts_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v_invariantUse_497_ = lean_ctor_get(v___x_496_, 0);
lean_inc_ref(v_invariantUse_497_);
lean_dec_ref_known(v___x_496_, 1);
v_cursorSuffix_498_ = lean_ctor_get(v_invariantUse_497_, 2);
lean_inc_ref(v_cursorSuffix_498_);
v_letMuts_499_ = lean_ctor_get(v_invariantUse_497_, 3);
lean_inc_ref(v_letMuts_499_);
lean_dec_ref(v_invariantUse_497_);
v___x_500_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2));
v___x_501_ = l_Lean_Expr_isAppOf(v_cursorSuffix_498_, v___x_500_);
lean_dec_ref(v_cursorSuffix_498_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_array_get(v___x_483_, v_letMuts_499_, v___x_502_);
lean_dec_ref(v_letMuts_499_);
v___x_504_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__5));
v___x_505_ = l_Lean_Expr_isAppOf(v___x_503_, v___x_504_);
lean_dec(v___x_503_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; uint8_t v_tag_507_; 
lean_dec(v_inv_464_);
v___x_506_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__7));
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
else
{
v_a_475_ = v___x_482_;
goto v___jp_474_;
}
}
else
{
lean_dec_ref(v_letMuts_499_);
v_a_475_ = v___x_482_;
goto v___jp_474_;
}
}
else
switch(lean_unbox(v___x_496_))
{
case 1:
{
v_a_475_ = v___x_482_;
goto v___jp_474_;
}
case 2:
{
lean_object* v___x_508_; uint8_t v_tag_509_; 
lean_dec(v_inv_464_);
v___x_508_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__7));
v_tag_509_ = 0;
struct lean_results_1 _res = {v___x_508_, v_tag_509_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v___y_491_);
v_a_475_ = v___x_482_;
goto v___jp_474_;
}
}
else
{
uint8_t v_tag_510_; 
lean_dec(v_inv_464_);
v_tag_510_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_510_};
return _res;
}
}
else
{
uint8_t v_tag_511_; 
lean_dec(v_inv_464_);
v_tag_511_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_511_};
return _res;
}
}
else
{
uint8_t v_tag_512_; 
lean_dec(v_inv_464_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_485_, v_tag_512_};
return _res;
}
}
v___jp_474_:
{
size_t v___x_476_; size_t v___x_477_; 
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_add(v_i_467_, v___x_476_);
lean_inc_ref(v_a_475_);
v_i_467_ = v___x_477_;
v_b_468_ = v_a_475_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___boxed(lean_object* v_inv_513_, lean_object* v_as_514_, lean_object* v_sz_515_, lean_object* v_i_516_, lean_object* v_b_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
size_t v_sz_boxed_523_; size_t v_i_boxed_524_; lean_object* v_res_525_; 
v_sz_boxed_523_ = lean_unbox_usize(v_sz_515_);
lean_dec(v_sz_515_);
v_i_boxed_524_ = lean_unbox_usize(v_i_516_);
lean_dec(v_i_516_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2(v_inv_513_, v_as_514_, v_sz_boxed_523_, v_i_boxed_524_, v_b_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec_ref(v_as_514_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn(lean_object* v_vcs_530_, lean_object* v_inv_531_, lean_object* v_letMutsTy_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_){
_start:
{
lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_544_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__0));
v___x_545_ = l_Lean_Expr_isAppOf(v_letMutsTy_532_, v___x_544_);
if (v___x_545_ == 0)
{
lean_dec(v_inv_531_);
goto v___jp_538_;
}
else
{
lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_546_ = l_Lean_Expr_getAppNumArgs(v_letMutsTy_532_);
v___x_547_ = lean_unsigned_to_nat(2u);
v___x_548_ = lean_nat_dec_lt(v___x_546_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_550_ = lean_nat_sub(v___x_546_, v___x_549_);
lean_dec(v___x_546_);
lean_inc(v___x_550_);
v___x_551_ = l_Lean_Expr_getRevArg_x21(v_letMutsTy_532_, v___x_550_);
v___x_552_ = l_Lean_Expr_cleanupAnnotations(v___x_551_);
lean_dec_ref(v___x_551_);
v___x_553_ = l_Lean_Expr_isApp(v___x_552_);
if (v___x_553_ == 0)
{
lean_dec_ref(v___x_552_);
lean_dec(v___x_550_);
lean_dec(v_inv_531_);
goto v___jp_541_;
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_554_ = l_Lean_Expr_appFnCleanup___redArg(v___x_552_);
v___x_555_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___closed__1));
v___x_556_ = l_Lean_Expr_isConstOf(v___x_554_, v___x_555_);
lean_dec_ref(v___x_554_);
if (v___x_556_ == 0)
{
lean_dec_ref(v___x_552_);
lean_dec(v___x_550_);
lean_dec(v_inv_531_);
goto v___jp_541_;
}
else
{
lean_object* v_arg_557_; lean_object* v___x_558_; lean_object* v_00_u03c3_559_; lean_object* v___x_560_; size_t v_sz_561_; size_t v___x_562_; lean_object* v___y_563_; uint8_t v___y_564_; 
v_arg_557_ = lean_ctor_get(v___x_552_, 1);
lean_inc_ref(v_arg_557_);
lean_dec_ref(v___x_552_);
v___x_558_ = lean_nat_sub(v___x_550_, v___x_549_);
lean_dec(v___x_550_);
v_00_u03c3_559_ = l_Lean_Expr_getRevArg_x21(v_letMutsTy_532_, v___x_558_);
v___x_560_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__0));
v_sz_561_ = lean_array_size(v_vcs_530_);
v___x_562_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2(v_inv_531_, v_vcs_530_, v_sz_561_, v___x_562_, v___x_560_, v_a_533_, v_a_534_, v_a_535_, v_a_536_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
lean_object* v_fst_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_576_; 
v_fst_565_ = lean_ctor_get(v___y_563_, 0);
v_isSharedCheck_576_ = !lean_is_exclusive(v___y_563_);
if (v_isSharedCheck_576_ == 0)
{
lean_object* v_unused_577_; 
v_unused_577_ = lean_ctor_get(v___y_563_, 1);
lean_dec(v_unused_577_);
v___x_567_ = v___y_563_;
v_isShared_568_ = v_isSharedCheck_576_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_fst_565_);
lean_dec(v___y_563_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_576_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
if (!lean_is_scalar(v_fst_565_))
{
lean_object* v_val_574_; uint8_t v_tag_575_; 
lean_del_object(v___x_567_);
lean_dec_ref(v_00_u03c3_559_);
lean_dec_ref(v_arg_557_);
v_val_574_ = lean_ctor_get(v_fst_565_, 0);
lean_inc(v_val_574_);
lean_dec_ref_known(v_fst_565_, 1);
v_tag_575_ = 0;
struct lean_results_1 _res = {v_val_574_, v_tag_575_};
return _res;
}
else
{
lean_object* v___x_570_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v_00_u03c3_559_);
lean_ctor_set(v___x_567_, 0, v_arg_557_);
v___x_570_ = v___x_567_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_arg_557_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_00_u03c3_559_);
v___x_570_ = v_reuseFailAlloc_573_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
lean_object* v___x_571_; uint8_t v_tag_572_; 
v___x_571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_571_, 0, v___x_570_);
v_tag_572_ = 0;
struct lean_results_1 _res = {v___x_571_, v_tag_572_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_578_; 
lean_dec_ref(v_00_u03c3_559_);
lean_dec_ref(v_arg_557_);
v_tag_578_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_578_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_546_);
lean_dec(v_inv_531_);
goto v___jp_538_;
}
}
v___jp_538_:
{
lean_object* v___x_539_; uint8_t v_tag_540_; 
v___x_539_ = lean_box(0);
v_tag_540_ = 0;
struct lean_results_1 _res = {v___x_539_, v_tag_540_};
return _res;
}
v___jp_541_:
{
lean_object* v___x_542_; uint8_t v_tag_543_; 
v___x_542_ = lean_box(0);
v_tag_543_ = 0;
struct lean_results_1 _res = {v___x_542_, v_tag_543_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn___boxed(lean_object* v_vcs_579_, lean_object* v_inv_580_, lean_object* v_letMutsTy_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn(v_vcs_579_, v_inv_580_, v_letMutsTy_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v_a_585_);
lean_dec_ref(v_a_584_);
lean_dec(v_a_583_);
lean_dec_ref(v_a_582_);
lean_dec_ref(v_letMutsTy_581_);
lean_dec_ref(v_vcs_579_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8(lean_object* v_dontRevert_588_, lean_object* v_as_589_, size_t v_i_590_, size_t v_stop_591_, lean_object* v_b_592_){
_start:
{
lean_object* v___y_594_; uint8_t v___x_598_; 
v___x_598_ = lean_usize_dec_eq(v_i_590_, v_stop_591_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_599_ = lean_array_uget_borrowed(v_as_589_, v_i_590_);
lean_inc_ref(v_dontRevert_588_);
lean_inc(v___x_599_);
v___x_600_ = lean_apply_1(v_dontRevert_588_, v___x_599_);
v___x_601_ = lean_unbox(v___x_600_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; 
lean_inc(v___x_599_);
v___x_602_ = lean_array_push(v_b_592_, v___x_599_);
v___y_594_ = v___x_602_;
goto v___jp_593_;
}
else
{
v___y_594_ = v_b_592_;
goto v___jp_593_;
}
}
else
{
lean_dec_ref(v_dontRevert_588_);
return v_b_592_;
}
v___jp_593_:
{
size_t v___x_595_; size_t v___x_596_; 
v___x_595_ = ((size_t)1ULL);
v___x_596_ = lean_usize_add(v_i_590_, v___x_595_);
v_i_590_ = v___x_596_;
v_b_592_ = v___y_594_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8___boxed(lean_object* v_dontRevert_603_, lean_object* v_as_604_, lean_object* v_i_605_, lean_object* v_stop_606_, lean_object* v_b_607_){
_start:
{
size_t v_i_boxed_608_; size_t v_stop_boxed_609_; lean_object* v_res_610_; 
v_i_boxed_608_ = lean_unbox_usize(v_i_605_);
lean_dec(v_i_605_);
v_stop_boxed_609_ = lean_unbox_usize(v_stop_606_);
lean_dec(v_stop_606_);
v_res_610_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8(v_dontRevert_603_, v_as_604_, v_i_boxed_608_, v_stop_boxed_609_, v_b_607_);
lean_dec_ref(v_as_604_);
return v_res_610_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0(size_t v_sz_611_, size_t v_i_612_, lean_object* v_bs_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
uint8_t v___x_619_; 
v___x_619_ = lean_usize_dec_lt(v_i_612_, v_sz_611_);
if (v___x_619_ == 0)
{
uint8_t v_tag_620_; 
v_tag_620_ = 0;
struct lean_results_1 _res = {v_bs_613_, v_tag_620_};
return _res;
}
else
{
lean_object* v_v_621_; lean_object* v___x_622_; lean_object* v_bs_x27_623_; lean_object* v___x_624_; 
v_v_621_ = lean_array_uget(v_bs_613_, v_i_612_);
v___x_622_ = lean_unsigned_to_nat(0u);
v_bs_x27_623_ = lean_array_uset(v_bs_613_, v_i_612_, v___x_622_);
v___x_624_ = lean_infer_type(v_v_621_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
if (lean_ptr_tag(v___x_624_) == 0)
{
lean_object* v_a_625_; size_t v___x_626_; size_t v___x_627_; lean_object* v___x_628_; 
v_a_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___x_624_, 1);
v___x_626_ = ((size_t)1ULL);
v___x_627_ = lean_usize_add(v_i_612_, v___x_626_);
v___x_628_ = lean_array_uset(v_bs_x27_623_, v_i_612_, v_a_625_);
v_i_612_ = v___x_627_;
v_bs_613_ = v___x_628_;
goto _start;
}
else
{
lean_object* v_a_631_; uint8_t v_tag_632_; 
lean_dec_ref(v_bs_x27_623_);
v_a_631_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___x_624_, 1);
v_tag_632_ = 1;
struct lean_results_1 _res = {v_a_631_, v_tag_632_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0___boxed(lean_object* v_sz_633_, lean_object* v_i_634_, lean_object* v_bs_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_){
_start:
{
size_t v_sz_boxed_641_; size_t v_i_boxed_642_; lean_object* v_res_643_; 
v_sz_boxed_641_ = lean_unbox_usize(v_sz_633_);
lean_dec(v_sz_633_);
v_i_boxed_642_ = lean_unbox_usize(v_i_634_);
lean_dec(v_i_634_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0(v_sz_boxed_641_, v_i_boxed_642_, v_bs_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
v_res_643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_643_, 0, _res.v0);
}
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5(lean_object* v_as_644_, size_t v_i_645_, size_t v_stop_646_, lean_object* v_b_647_){
_start:
{
uint8_t v___x_648_; 
v___x_648_ = lean_usize_dec_eq(v_i_645_, v_stop_646_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; size_t v___x_652_; size_t v___x_653_; 
v___x_649_ = lean_array_uget_borrowed(v_as_644_, v_i_645_);
v___x_650_ = l_Lean_Expr_fvarId_x21(v___x_649_);
v___x_651_ = l_Lean_FVarIdSet_insert(v_b_647_, v___x_650_);
v___x_652_ = ((size_t)1ULL);
v___x_653_ = lean_usize_add(v_i_645_, v___x_652_);
v_i_645_ = v___x_653_;
v_b_647_ = v___x_651_;
goto _start;
}
else
{
return v_b_647_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5___boxed(lean_object* v_as_655_, lean_object* v_i_656_, lean_object* v_stop_657_, lean_object* v_b_658_){
_start:
{
size_t v_i_boxed_659_; size_t v_stop_boxed_660_; lean_object* v_res_661_; 
v_i_boxed_659_ = lean_unbox_usize(v_i_656_);
lean_dec(v_i_656_);
v_stop_boxed_660_ = lean_unbox_usize(v_stop_657_);
lean_dec(v_stop_657_);
v_res_661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5(v_as_655_, v_i_boxed_659_, v_stop_boxed_660_, v_b_658_);
lean_dec_ref(v_as_655_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6(lean_object* v_dontRevert_662_, lean_object* v_as_663_, size_t v_i_664_, size_t v_stop_665_, lean_object* v_b_666_){
_start:
{
lean_object* v___y_668_; uint8_t v___x_672_; 
v___x_672_ = lean_usize_dec_eq(v_i_664_, v_stop_665_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; uint8_t v___x_676_; 
v___x_673_ = lean_array_uget_borrowed(v_as_663_, v_i_664_);
v___x_674_ = l_Lean_Expr_fvarId_x21(v___x_673_);
lean_inc_ref(v_dontRevert_662_);
v___x_675_ = lean_apply_1(v_dontRevert_662_, v___x_674_);
v___x_676_ = lean_unbox(v___x_675_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; 
lean_inc(v___x_673_);
v___x_677_ = lean_array_push(v_b_666_, v___x_673_);
v___y_668_ = v___x_677_;
goto v___jp_667_;
}
else
{
v___y_668_ = v_b_666_;
goto v___jp_667_;
}
}
else
{
lean_dec_ref(v_dontRevert_662_);
return v_b_666_;
}
v___jp_667_:
{
size_t v___x_669_; size_t v___x_670_; 
v___x_669_ = ((size_t)1ULL);
v___x_670_ = lean_usize_add(v_i_664_, v___x_669_);
v_i_664_ = v___x_670_;
v_b_666_ = v___y_668_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6___boxed(lean_object* v_dontRevert_678_, lean_object* v_as_679_, lean_object* v_i_680_, lean_object* v_stop_681_, lean_object* v_b_682_){
_start:
{
size_t v_i_boxed_683_; size_t v_stop_boxed_684_; lean_object* v_res_685_; 
v_i_boxed_683_ = lean_unbox_usize(v_i_680_);
lean_dec(v_i_680_);
v_stop_boxed_684_ = lean_unbox_usize(v_stop_681_);
lean_dec(v_stop_681_);
v_res_685_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6(v_dontRevert_678_, v_as_679_, v_i_boxed_683_, v_stop_boxed_684_, v_b_682_);
lean_dec_ref(v_as_679_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4(lean_object* v_as_686_, size_t v_i_687_, size_t v_stop_688_, lean_object* v_b_689_){
_start:
{
uint8_t v___x_690_; 
v___x_690_ = lean_usize_dec_eq(v_i_687_, v_stop_688_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_692_; size_t v___x_693_; size_t v___x_694_; 
v___x_691_ = lean_array_uget_borrowed(v_as_686_, v_i_687_);
lean_inc(v___x_691_);
v___x_692_ = l_Lean_collectFVars(v_b_689_, v___x_691_);
v___x_693_ = ((size_t)1ULL);
v___x_694_ = lean_usize_add(v_i_687_, v___x_693_);
v_i_687_ = v___x_694_;
v_b_689_ = v___x_692_;
goto _start;
}
else
{
return v_b_689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4___boxed(lean_object* v_as_696_, lean_object* v_i_697_, lean_object* v_stop_698_, lean_object* v_b_699_){
_start:
{
size_t v_i_boxed_700_; size_t v_stop_boxed_701_; lean_object* v_res_702_; 
v_i_boxed_700_ = lean_unbox_usize(v_i_697_);
lean_dec(v_i_697_);
v_stop_boxed_701_ = lean_unbox_usize(v_stop_698_);
lean_dec(v_stop_698_);
v_res_702_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4(v_as_696_, v_i_boxed_700_, v_stop_boxed_701_, v_b_699_);
lean_dec_ref(v_as_696_);
return v_res_702_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg(lean_object* v_k_703_, lean_object* v_t_704_){
_start:
{
if (!lean_is_scalar(v_t_704_))
{
lean_object* v_k_705_; lean_object* v_l_706_; lean_object* v_r_707_; uint8_t v___x_708_; 
v_k_705_ = lean_ctor_get(v_t_704_, 1);
v_l_706_ = lean_ctor_get(v_t_704_, 3);
v_r_707_ = lean_ctor_get(v_t_704_, 4);
v___x_708_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_703_, v_k_705_);
switch(v___x_708_)
{
case 0:
{
v_t_704_ = v_l_706_;
goto _start;
}
case 1:
{
uint8_t v___x_710_; 
v___x_710_ = 1;
return v___x_710_;
}
case 2:
{
v_t_704_ = v_r_707_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg___boxed(lean_object* v_k_713_, lean_object* v_t_714_){
_start:
{
uint8_t v_res_715_; lean_object* v_r_716_; 
v_res_715_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg(v_k_713_, v_t_714_);
lean_dec(v_t_714_);
lean_dec(v_k_713_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3(lean_object* v___y_717_, lean_object* v_dontRevert_718_, lean_object* v_as_719_, size_t v_i_720_, size_t v_stop_721_, lean_object* v_b_722_){
_start:
{
lean_object* v___y_724_; uint8_t v___x_728_; 
v___x_728_ = lean_usize_dec_eq(v_i_720_, v_stop_721_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_729_ = lean_array_uget_borrowed(v_as_719_, v_i_720_);
v___x_730_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg(v___x_729_, v___y_717_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; uint8_t v___x_732_; 
lean_inc_ref(v_dontRevert_718_);
lean_inc(v___x_729_);
v___x_731_ = lean_apply_1(v_dontRevert_718_, v___x_729_);
v___x_732_ = lean_unbox(v___x_731_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; 
lean_inc(v___x_729_);
v___x_733_ = lean_array_push(v_b_722_, v___x_729_);
v___y_724_ = v___x_733_;
goto v___jp_723_;
}
else
{
v___y_724_ = v_b_722_;
goto v___jp_723_;
}
}
else
{
v___y_724_ = v_b_722_;
goto v___jp_723_;
}
}
else
{
lean_dec_ref(v_dontRevert_718_);
return v_b_722_;
}
v___jp_723_:
{
size_t v___x_725_; size_t v___x_726_; 
v___x_725_ = ((size_t)1ULL);
v___x_726_ = lean_usize_add(v_i_720_, v___x_725_);
v_i_720_ = v___x_726_;
v_b_722_ = v___y_724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3___boxed(lean_object* v___y_734_, lean_object* v_dontRevert_735_, lean_object* v_as_736_, lean_object* v_i_737_, lean_object* v_stop_738_, lean_object* v_b_739_){
_start:
{
size_t v_i_boxed_740_; size_t v_stop_boxed_741_; lean_object* v_res_742_; 
v_i_boxed_740_ = lean_unbox_usize(v_i_737_);
lean_dec(v_i_737_);
v_stop_boxed_741_ = lean_unbox_usize(v_stop_738_);
lean_dec(v_stop_738_);
v_res_742_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3(v___y_734_, v_dontRevert_735_, v_as_736_, v_i_boxed_740_, v_stop_boxed_741_, v_b_739_);
lean_dec_ref(v_as_736_);
lean_dec(v___y_734_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1(size_t v_sz_743_, size_t v_i_744_, lean_object* v_bs_745_){
_start:
{
uint8_t v___x_746_; 
v___x_746_ = lean_usize_dec_lt(v_i_744_, v_sz_743_);
if (v___x_746_ == 0)
{
return v_bs_745_;
}
else
{
lean_object* v_v_747_; lean_object* v___x_748_; lean_object* v_bs_x27_749_; lean_object* v___x_750_; size_t v___x_751_; size_t v___x_752_; lean_object* v___x_753_; 
v_v_747_ = lean_array_uget(v_bs_745_, v_i_744_);
v___x_748_ = lean_unsigned_to_nat(0u);
v_bs_x27_749_ = lean_array_uset(v_bs_745_, v_i_744_, v___x_748_);
v___x_750_ = l_Lean_mkFVar(v_v_747_);
v___x_751_ = ((size_t)1ULL);
v___x_752_ = lean_usize_add(v_i_744_, v___x_751_);
v___x_753_ = lean_array_uset(v_bs_x27_749_, v_i_744_, v___x_750_);
v_i_744_ = v___x_752_;
v_bs_745_ = v___x_753_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1___boxed(lean_object* v_sz_755_, lean_object* v_i_756_, lean_object* v_bs_757_){
_start:
{
size_t v_sz_boxed_758_; size_t v_i_boxed_759_; lean_object* v_res_760_; 
v_sz_boxed_758_ = lean_unbox_usize(v_sz_755_);
lean_dec(v_sz_755_);
v_i_boxed_759_ = lean_unbox_usize(v_i_756_);
lean_dec(v_i_756_);
v_res_760_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1(v_sz_boxed_758_, v_i_boxed_759_, v_bs_757_);
return v_res_760_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_763_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0));
v___x_764_ = lean_box(1);
v___x_765_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_764_, v___x_763_);
return v___x_765_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg(lean_object* v_dontRevert_766_, lean_object* v_a_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v___x_773_; lean_object* v___y_775_; size_t v___y_776_; lean_object* v___y_777_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___y_789_; size_t v___y_790_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___x_798_; lean_object* v___y_800_; lean_object* v___y_801_; size_t v___y_802_; lean_object* v___y_803_; uint8_t v___x_808_; uint8_t v___x_809_; lean_object* v___y_810_; uint8_t v___y_811_; 
v___x_773_ = lean_unsigned_to_nat(0u);
v___x_786_ = lean_box(1);
v___x_787_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0));
v___x_798_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1);
v___x_808_ = 0;
v___x_809_ = 1;
lean_inc_ref(v_a_767_);
{
struct lean_results_1 _res = l_Lean_Meta_collectForwardDeps(v_a_767_, v___x_808_, v___x_809_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
lean_object* v___y_813_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_826_ = lean_array_get_size(v___y_810_);
v___x_827_ = lean_nat_dec_lt(v___x_773_, v___x_826_);
if (v___x_827_ == 0)
{
lean_dec(v___y_810_);
v___y_813_ = v___x_787_;
goto v___jp_812_;
}
else
{
size_t v___x_828_; size_t v___x_829_; lean_object* v___x_830_; 
v___x_828_ = ((size_t)0ULL);
v___x_829_ = lean_usize_of_nat(v___x_826_);
lean_inc_ref(v_dontRevert_766_);
v___x_830_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__6(v_dontRevert_766_, v___y_810_, v___x_828_, v___x_829_, v___x_787_);
lean_dec(v___y_810_);
v___y_813_ = v___x_830_;
goto v___jp_812_;
}
v___jp_812_:
{
lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_814_ = lean_array_get_size(v___y_813_);
v___x_815_ = lean_array_get_size(v_a_767_);
lean_dec_ref(v_a_767_);
v___x_816_ = lean_nat_dec_eq(v___x_814_, v___x_815_);
if (v___x_816_ == 0)
{
size_t v_sz_817_; size_t v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v_sz_817_ = lean_array_size(v___y_813_);
v___x_818_ = ((size_t)0ULL);
lean_inc_ref(v___y_813_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__0(v_sz_817_, v___x_818_, v___y_813_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
if (v___y_820_ == 0)
{
uint8_t v___x_821_; 
v___x_821_ = lean_nat_dec_lt(v___x_773_, v___x_814_);
if (v___x_821_ == 0)
{
v___y_800_ = v___y_813_;
v___y_801_ = v___y_819_;
v___y_802_ = v___x_818_;
v___y_803_ = v___x_786_;
goto v___jp_799_;
}
else
{
size_t v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_usize_of_nat(v___x_814_);
v___x_823_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__5(v___y_813_, v___x_818_, v___x_822_, v___x_786_);
v___y_800_ = v___y_813_;
v___y_801_ = v___y_819_;
v___y_802_ = v___x_818_;
v___y_803_ = v___x_823_;
goto v___jp_799_;
}
}
else
{
uint8_t v_tag_824_; 
lean_dec_ref(v___y_813_);
lean_dec_ref(v_dontRevert_766_);
v_tag_824_ = 1;
struct lean_results_1 _res = {v___y_819_, v_tag_824_};
return _res;
}
}
else
{
uint8_t v_tag_825_; 
lean_dec_ref(v_dontRevert_766_);
v_tag_825_ = 0;
struct lean_results_1 _res = {v___y_813_, v_tag_825_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_767_);
lean_dec_ref(v_dontRevert_766_);
struct lean_results_1 _res = {v___y_810_, v___y_811_};
return _res;
}
v___jp_774_:
{
size_t v_sz_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v_sz_778_ = lean_array_size(v___y_777_);
lean_inc_ref(v___y_777_);
v___x_779_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1(v_sz_778_, v___y_776_, v___y_777_);
v___x_780_ = l_Array_append___redArg(v___y_775_, v___x_779_);
lean_dec_ref(v___x_779_);
v___x_781_ = lean_array_get_size(v___y_777_);
lean_dec_ref(v___y_777_);
v___x_782_ = lean_nat_dec_eq(v___x_781_, v___x_773_);
if (v___x_782_ == 0)
{
v_a_767_ = v___x_780_;
goto _start;
}
else
{
uint8_t v_tag_785_; 
lean_dec_ref(v_dontRevert_766_);
v_tag_785_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_785_};
return _res;
}
}
v___jp_788_:
{
lean_object* v_fvarIds_793_; lean_object* v___x_794_; uint8_t v___x_795_; 
v_fvarIds_793_ = lean_ctor_get(v___y_792_, 2);
lean_inc_ref(v_fvarIds_793_);
lean_dec_ref(v___y_792_);
v___x_794_ = lean_array_get_size(v_fvarIds_793_);
v___x_795_ = lean_nat_dec_lt(v___x_773_, v___x_794_);
if (v___x_795_ == 0)
{
lean_dec_ref(v_fvarIds_793_);
lean_dec(v___y_791_);
v___y_775_ = v___y_789_;
v___y_776_ = v___y_790_;
v___y_777_ = v___x_787_;
goto v___jp_774_;
}
else
{
size_t v___x_796_; lean_object* v___x_797_; 
v___x_796_ = lean_usize_of_nat(v___x_794_);
lean_inc_ref(v_dontRevert_766_);
v___x_797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__3(v___y_791_, v_dontRevert_766_, v_fvarIds_793_, v___y_790_, v___x_796_, v___x_787_);
lean_dec_ref(v_fvarIds_793_);
lean_dec(v___y_791_);
v___y_775_ = v___y_789_;
v___y_776_ = v___y_790_;
v___y_777_ = v___x_797_;
goto v___jp_774_;
}
}
v___jp_799_:
{
lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_804_ = lean_array_get_size(v___y_801_);
v___x_805_ = lean_nat_dec_lt(v___x_773_, v___x_804_);
if (v___x_805_ == 0)
{
lean_dec_ref(v___y_801_);
v___y_789_ = v___y_800_;
v___y_790_ = v___y_802_;
v___y_791_ = v___y_803_;
v___y_792_ = v___x_798_;
goto v___jp_788_;
}
else
{
size_t v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_usize_of_nat(v___x_804_);
v___x_807_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__4(v___y_801_, v___y_802_, v___x_806_, v___x_798_);
lean_dec_ref(v___y_801_);
v___y_789_ = v___y_800_;
v___y_790_ = v___y_802_;
v___y_791_ = v___y_803_;
v___y_792_ = v___x_807_;
goto v___jp_788_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___boxed(lean_object* v_dontRevert_831_, lean_object* v_a_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v_res_838_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg(v_dontRevert_831_, v_a_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert(lean_object* v_e_839_, lean_object* v_dontRevert_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v___y_847_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v_fvarIds_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__0));
v___x_855_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg___closed__1);
v___x_856_ = l_Lean_collectFVars(v___x_855_, v_e_839_);
v_fvarIds_857_ = lean_ctor_get(v___x_856_, 2);
lean_inc_ref(v_fvarIds_857_);
lean_dec_ref(v___x_856_);
v___x_858_ = lean_array_get_size(v_fvarIds_857_);
v___x_859_ = lean_nat_dec_lt(v___x_853_, v___x_858_);
if (v___x_859_ == 0)
{
lean_dec_ref(v_fvarIds_857_);
v___y_847_ = v___x_854_;
goto v___jp_846_;
}
else
{
size_t v___x_860_; size_t v___x_861_; lean_object* v___x_862_; 
v___x_860_ = ((size_t)0ULL);
v___x_861_ = lean_usize_of_nat(v___x_858_);
lean_inc_ref(v_dontRevert_840_);
v___x_862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__8(v_dontRevert_840_, v_fvarIds_857_, v___x_860_, v___x_861_, v___x_854_);
lean_dec_ref(v_fvarIds_857_);
v___y_847_ = v___x_862_;
goto v___jp_846_;
}
v___jp_846_:
{
size_t v_sz_848_; size_t v___x_849_; lean_object* v_xs_850_; 
v_sz_848_ = lean_array_size(v___y_847_);
v___x_849_ = ((size_t)0ULL);
v_xs_850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__1(v_sz_848_, v___x_849_, v___y_847_);
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg(v_dontRevert_840_, v_xs_850_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert___boxed(lean_object* v_e_863_, lean_object* v_dontRevert_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert(v_e_863_, v_dontRevert_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
lean_dec_ref(v_a_865_);
return v_res_870_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2(lean_object* v_00_u03b2_871_, lean_object* v_k_872_, lean_object* v_t_873_){
_start:
{
uint8_t v___x_874_; 
v___x_874_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___redArg(v_k_872_, v_t_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2___boxed(lean_object* v_00_u03b2_875_, lean_object* v_k_876_, lean_object* v_t_877_){
_start:
{
uint8_t v_res_878_; lean_object* v_r_879_; 
v_res_878_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__2(v_00_u03b2_875_, v_k_876_, v_t_877_);
lean_dec(v_t_877_);
lean_dec(v_k_876_);
v_r_879_ = lean_box(v_res_878_);
return v_r_879_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7(lean_object* v_dontRevert_880_, lean_object* v_inst_881_, lean_object* v_a_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___redArg(v_dontRevert_880_, v_a_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7___boxed(lean_object* v_dontRevert_890_, lean_object* v_inst_891_, lean_object* v_a_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
lean_object* v_res_898_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert_spec__7(v_dontRevert_890_, v_inst_891_, v_a_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec(v___y_896_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg(lean_object* v_a_905_, lean_object* v___x_906_, lean_object* v___x_907_, lean_object* v_i_908_, lean_object* v_a_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v_zero_915_; uint8_t v_isZero_916_; 
v_zero_915_ = lean_unsigned_to_nat(0u);
v_isZero_916_ = lean_nat_dec_eq(v_i_908_, v_zero_915_);
if (v_isZero_916_ == 1)
{
uint8_t v_tag_917_; 
lean_dec(v_i_908_);
lean_dec(v___x_907_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v_a_909_, v_tag_917_};
return _res;
}
else
{
lean_object* v_one_918_; lean_object* v_n_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v_one_918_ = lean_unsigned_to_nat(1u);
v_n_919_ = lean_nat_sub(v_i_908_, v_one_918_);
lean_dec(v_i_908_);
v___x_920_ = lean_array_fget_borrowed(v_a_905_, v_n_919_);
v___x_921_ = l_Lean_LocalContext_getFVar_x21(v___x_906_, v___x_920_);
if (lean_ptr_tag(v___x_921_) == 0)
{
lean_object* v_userName_922_; lean_object* v_type_923_; uint8_t v_bi_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
v_userName_922_ = lean_ctor_get(v___x_921_, 2);
lean_inc(v_userName_922_);
v_type_923_ = lean_ctor_get(v___x_921_, 3);
lean_inc_ref(v_type_923_);
v_bi_924_ = lean_ctor_get_uint8(v___x_921_, sizeof(void*)*4);
lean_dec_ref_known(v___x_921_, 4);
v___x_925_ = l_Lean_Expr_headBeta(v_type_923_);
lean_dec_ref(v_type_923_);
v___x_926_ = lean_expr_abstract_range(v___x_925_, v_n_919_, v_a_905_);
lean_dec_ref(v___x_925_);
lean_inc_ref(v___x_926_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_926_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_929_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1));
v___x_930_ = lean_box(0);
lean_inc_n(v___x_907_, 2);
v___x_931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_907_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_932_, 0, v___y_927_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v___x_933_ = l_Lean_mkConst(v___x_929_, v___x_932_);
v___x_934_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v___x_907_);
lean_inc_ref(v___x_926_);
v___x_935_ = l_Lean_mkLambda(v_userName_922_, v_bi_924_, v___x_926_, v_a_909_);
v___x_936_ = l_Lean_mkApp3(v___x_933_, v___x_926_, v___x_934_, v___x_935_);
v_i_908_ = v_n_919_;
v_a_909_ = v___x_936_;
goto _start;
}
else
{
uint8_t v_tag_939_; 
lean_dec_ref(v___x_926_);
lean_dec(v_userName_922_);
lean_dec(v_n_919_);
lean_dec_ref(v_a_909_);
lean_dec(v___x_907_);
v_tag_939_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_939_};
return _res;
}
}
else
{
uint8_t v_nondep_940_; 
v_nondep_940_ = lean_ctor_get_uint8(v___x_921_, sizeof(void*)*5);
if (v_nondep_940_ == 0)
{
lean_object* v_userName_941_; lean_object* v_type_942_; lean_object* v_value_943_; uint8_t v___x_944_; 
v_userName_941_ = lean_ctor_get(v___x_921_, 2);
lean_inc(v_userName_941_);
v_type_942_ = lean_ctor_get(v___x_921_, 3);
lean_inc_ref(v_type_942_);
v_value_943_ = lean_ctor_get(v___x_921_, 4);
lean_inc_ref(v_value_943_);
lean_dec_ref_known(v___x_921_, 5);
v___x_944_ = lean_expr_has_loose_bvar(v_a_909_, v_zero_915_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
lean_dec_ref(v_value_943_);
lean_dec_ref(v_type_942_);
lean_dec(v_userName_941_);
v___x_945_ = lean_expr_lower_loose_bvars(v_a_909_, v_one_918_, v_one_918_);
lean_dec_ref(v_a_909_);
v_i_908_ = v_n_919_;
v_a_909_ = v___x_945_;
goto _start;
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_948_ = l_Lean_Expr_headBeta(v_type_942_);
lean_dec_ref(v_type_942_);
v___x_949_ = lean_expr_abstract_range(v___x_948_, v_n_919_, v_a_905_);
lean_dec_ref(v___x_948_);
v___x_950_ = lean_expr_abstract_range(v_value_943_, v_n_919_, v_a_905_);
lean_dec_ref(v_value_943_);
v___x_951_ = l_Lean_Expr_letE___override(v_userName_941_, v___x_949_, v___x_950_, v_a_909_, v_nondep_940_);
v_i_908_ = v_n_919_;
v_a_909_ = v___x_951_;
goto _start;
}
}
else
{
lean_object* v_userName_954_; lean_object* v_type_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___y_958_; uint8_t v___y_959_; 
v_userName_954_ = lean_ctor_get(v___x_921_, 2);
lean_inc(v_userName_954_);
v_type_955_ = lean_ctor_get(v___x_921_, 3);
lean_inc_ref(v_type_955_);
lean_dec_ref_known(v___x_921_, 5);
v___x_956_ = l_Lean_Expr_headBeta(v_type_955_);
lean_dec_ref(v_type_955_);
v___x_957_ = lean_expr_abstract_range(v___x_956_, v_n_919_, v_a_905_);
lean_dec_ref(v___x_956_);
lean_inc_ref(v___x_957_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_957_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
if (v___y_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_960_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1));
v___x_961_ = lean_box(0);
lean_inc_n(v___x_907_, 2);
v___x_962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_907_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
v___x_963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_963_, 0, v___y_958_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
v___x_964_ = l_Lean_mkConst(v___x_960_, v___x_963_);
v___x_965_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v___x_907_);
v___x_966_ = 0;
lean_inc_ref(v___x_957_);
v___x_967_ = l_Lean_mkLambda(v_userName_954_, v___x_966_, v___x_957_, v_a_909_);
v___x_968_ = l_Lean_mkApp3(v___x_964_, v___x_957_, v___x_965_, v___x_967_);
v_i_908_ = v_n_919_;
v_a_909_ = v___x_968_;
goto _start;
}
else
{
uint8_t v_tag_971_; 
lean_dec_ref(v___x_957_);
lean_dec(v_userName_954_);
lean_dec(v_n_919_);
lean_dec_ref(v_a_909_);
lean_dec(v___x_907_);
v_tag_971_ = 1;
struct lean_results_1 _res = {v___y_958_, v_tag_971_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___boxed(lean_object* v_a_972_, lean_object* v___x_973_, lean_object* v___x_974_, lean_object* v_i_975_, lean_object* v_a_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_res_982_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg(v_a_972_, v___x_973_, v___x_974_, v_i_975_, v_a_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_);
v_res_982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_982_, 0, _res.v0);
}
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec_ref(v___x_973_);
lean_dec_ref(v_a_972_);
return v_res_982_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept(lean_object* v_e_987_, lean_object* v_dontRevert_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
lean_object* v___x_994_; lean_object* v___y_995_; uint8_t v___y_996_; 
v___x_994_ = lean_box(0);
lean_inc_ref(v_e_987_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectFVarsToRevert(v_e_987_, v_dontRevert_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_object* v_lctx_997_; lean_object* v___x_998_; 
v_lctx_997_ = lean_ctor_get(v_a_989_, 2);
lean_inc_ref(v_e_987_);
v___x_998_ = lean_infer_type(v_e_987_, v_a_989_, v_a_990_, v_a_991_, v_a_992_);
if (lean_ptr_tag(v___x_998_) == 0)
{
lean_object* v_a_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
v_a_999_ = lean_ctor_get(v___x_998_, 0);
lean_inc(v_a_999_);
lean_dec_ref_known(v___x_998_, 1);
v___x_1000_ = l_Lean_Expr_cleanupAnnotations(v_a_999_);
lean_dec(v_a_999_);
v___x_1001_ = l_Lean_Expr_isApp(v___x_1000_);
if (v___x_1001_ == 0)
{
uint8_t v_tag_1002_; 
lean_dec_ref(v___x_1000_);
lean_dec(v___y_995_);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v_e_987_, v_tag_1002_};
return _res;
}
else
{
lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1003_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1000_);
lean_dec_ref(v___x_1000_);
v___x_1004_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___closed__0));
v___x_1005_ = l_Lean_Expr_isConstOf(v___x_1003_, v___x_1004_);
if (v___x_1005_ == 0)
{
uint8_t v_tag_1006_; 
lean_dec_ref(v___x_1003_);
lean_dec(v___y_995_);
v_tag_1006_ = 0;
struct lean_results_1 _res = {v_e_987_, v_tag_1006_};
return _res;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___y_1012_; uint8_t v___y_1013_; 
v___x_1007_ = l_Lean_Expr_constLevels_x21(v___x_1003_);
lean_dec_ref(v___x_1003_);
v___x_1008_ = lean_unsigned_to_nat(0u);
v___x_1009_ = l_List_get_x21Internal___redArg(v___x_994_, v___x_1007_, v___x_1008_);
lean_dec(v___x_1007_);
v___x_1010_ = lean_array_get_size(v___y_995_);
v___x_1011_ = lean_expr_abstract(v_e_987_, v___y_995_);
lean_dec_ref(v_e_987_);
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg(v___y_995_, v_lctx_997_, v___x_1009_, v___x_1010_, v___x_1011_, v_a_989_, v_a_990_, v_a_991_, v_a_992_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
lean_dec(v___y_995_);
struct lean_results_1 _res = {v___y_1012_, v___y_1013_};
return _res;
}
}
}
else
{
lean_dec(v___y_995_);
lean_dec_ref(v_e_987_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_998_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_998_);
lean_dec_ref(v___x_998_);
return _res;
}
}
else
{
uint8_t v_tag_1014_; 
lean_dec_ref(v_e_987_);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___y_995_, v_tag_1014_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___boxed(lean_object* v_e_1015_, lean_object* v_dontRevert_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept(v_e_1015_, v_dontRevert_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v_a_1020_);
lean_dec_ref(v_a_1019_);
lean_dec(v_a_1018_);
lean_dec_ref(v_a_1017_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0(lean_object* v_a_1023_, lean_object* v___x_1024_, lean_object* v___x_1025_, lean_object* v_n_1026_, lean_object* v_i_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg(v_a_1023_, v___x_1024_, v___x_1025_, v_i_1027_, v_a_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___boxed(lean_object* v_a_1037_, lean_object* v___x_1038_, lean_object* v___x_1039_, lean_object* v_n_1040_, lean_object* v_i_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0(v_a_1037_, v___x_1038_, v___x_1039_, v_n_1040_, v_i_1041_, v_a_1042_, v_a_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1049_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v_n_1040_);
lean_dec_ref(v___x_1038_);
lean_dec_ref(v_a_1037_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd(lean_object* v_lvl_1056_, lean_object* v_lhs_1057_, lean_object* v_rhs_1058_){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1059_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1));
v___x_1060_ = lean_box(0);
lean_inc(v_lvl_1056_);
v___x_1061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1061_, 0, v_lvl_1056_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
v___x_1062_ = l_Lean_mkConst(v___x_1059_, v___x_1061_);
v___x_1063_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v_lvl_1056_);
v___x_1064_ = l_Lean_mkApp3(v___x_1062_, v___x_1063_, v_lhs_1057_, v_rhs_1058_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr(lean_object* v_lvl_1071_, lean_object* v_lhs_1072_, lean_object* v_rhs_1073_){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1074_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1));
v___x_1075_ = lean_box(0);
lean_inc(v_lvl_1071_);
v___x_1076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_lvl_1071_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
v___x_1077_ = l_Lean_mkConst(v___x_1074_, v___x_1076_);
v___x_1078_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v_lvl_1071_);
v___x_1079_ = l_Lean_mkApp3(v___x_1077_, v___x_1078_, v_lhs_1072_, v_rhs_1073_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SuccessPoint_clause(lean_object* v_p_1080_){
_start:
{
lean_object* v_lvl_1081_; lean_object* v_cursorPred_1082_; lean_object* v_letMutsPred_1083_; lean_object* v___x_1084_; 
v_lvl_1081_ = lean_ctor_get(v_p_1080_, 0);
lean_inc(v_lvl_1081_);
v_cursorPred_1082_ = lean_ctor_get(v_p_1080_, 1);
lean_inc_ref(v_cursorPred_1082_);
v_letMutsPred_1083_ = lean_ctor_get(v_p_1080_, 2);
lean_inc_ref(v_letMutsPred_1083_);
lean_dec_ref(v_p_1080_);
v___x_1084_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd(v_lvl_1081_, v_cursorPred_1082_, v_letMutsPred_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorIdx___impl(lean_object* v_x_1085_){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_obj_tag_nat(v_x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorIdx___impl___boxed(lean_object* v_x_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorIdx___impl(v_x_1087_);
lean_dec(v_x_1087_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(lean_object* v_t_1089_, lean_object* v_k_1090_){
_start:
{
if (lean_obj_tag(v_t_1089_) == 3)
{
lean_object* v_e_1091_; lean_object* v___x_1092_; 
v_e_1091_ = lean_ctor_get(v_t_1089_, 0);
lean_inc_ref(v_e_1091_);
lean_dec_ref_known(v_t_1089_, 1);
v___x_1092_ = lean_apply_1(v_k_1090_, v_e_1091_);
return v___x_1092_;
}
else
{
lean_dec(v_t_1089_);
return v_k_1090_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim(lean_object* v_motive_1093_, lean_object* v_ctorIdx_1094_, lean_object* v_t_1095_, lean_object* v_h_1096_, lean_object* v_k_1097_){
_start:
{
lean_object* v___x_1098_; 
v___x_1098_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1095_, v_k_1097_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___boxed(lean_object* v_motive_1099_, lean_object* v_ctorIdx_1100_, lean_object* v_t_1101_, lean_object* v_h_1102_, lean_object* v_k_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim(v_motive_1099_, v_ctorIdx_1100_, v_t_1101_, v_h_1102_, v_k_1103_);
lean_dec(v_ctorIdx_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_punit_elim___redArg(lean_object* v_t_1105_, lean_object* v_punit_1106_){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1105_, v_punit_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_punit_elim(lean_object* v_motive_1108_, lean_object* v_t_1109_, lean_object* v_h_1110_, lean_object* v_punit_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1109_, v_punit_1111_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_false_elim___redArg(lean_object* v_t_1113_, lean_object* v_false_1114_){
_start:
{
lean_object* v___x_1115_; 
v___x_1115_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1113_, v_false_1114_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_false_elim(lean_object* v_motive_1116_, lean_object* v_t_1117_, lean_object* v_h_1118_, lean_object* v_false_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1117_, v_false_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_true_elim___redArg(lean_object* v_t_1121_, lean_object* v_true_1122_){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1121_, v_true_1122_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_true_elim(lean_object* v_motive_1124_, lean_object* v_t_1125_, lean_object* v_h_1126_, lean_object* v_true_1127_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1125_, v_true_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_other_elim___redArg(lean_object* v_t_1129_, lean_object* v_other_1130_){
_start:
{
lean_object* v___x_1131_; 
v___x_1131_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1129_, v_other_1130_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_other_elim(lean_object* v_motive_1132_, lean_object* v_t_1133_, lean_object* v_h_1134_, lean_object* v_other_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_ExceptCondsDefault_ctorElim___redArg(v_t_1133_, v_other_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg(lean_object* v_a_1137_){
_start:
{
lean_object* v_snd_1139_; lean_object* v_fst_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1180_; 
v_snd_1139_ = lean_ctor_get(v_a_1137_, 1);
v_fst_1140_ = lean_ctor_get(v_a_1137_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_a_1137_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1142_ = v_a_1137_;
v_isShared_1143_ = v_isSharedCheck_1180_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_snd_1139_);
lean_inc(v_fst_1140_);
lean_dec(v_a_1137_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1180_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v_fst_1144_; lean_object* v_snd_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1179_; 
v_fst_1144_ = lean_ctor_get(v_snd_1139_, 0);
v_snd_1145_ = lean_ctor_get(v_snd_1139_, 1);
v_isSharedCheck_1179_ = !lean_is_exclusive(v_snd_1139_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1147_ = v_snd_1139_;
v_isShared_1148_ = v_isSharedCheck_1179_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_snd_1145_);
lean_inc(v_fst_1144_);
lean_dec(v_snd_1139_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1179_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1149_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2));
v___x_1150_ = lean_unsigned_to_nat(4u);
v___x_1151_ = l_Lean_Expr_isAppOfArity(v_fst_1144_, v___x_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1153_; 
if (v_isShared_1148_ == 0)
{
v___x_1153_ = v___x_1147_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_fst_1144_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_snd_1145_);
v___x_1153_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1155_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 1, v___x_1153_);
v___x_1155_ = v___x_1142_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_fst_1140_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v___x_1153_);
v___x_1155_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
uint8_t v_tag_1156_; 
v_tag_1156_ = 0;
struct lean_results_1 _res = {v___x_1155_, v_tag_1156_};
return _res;
}
}
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1172_; 
v___x_1159_ = lean_unsigned_to_nat(3u);
v___x_1160_ = lean_unsigned_to_nat(2u);
v___x_1161_ = l_Lean_Expr_getAppNumArgs(v_fst_1144_);
v___x_1162_ = lean_nat_sub(v___x_1161_, v___x_1160_);
v___x_1163_ = lean_unsigned_to_nat(1u);
v___x_1164_ = lean_nat_sub(v___x_1162_, v___x_1163_);
lean_dec(v___x_1162_);
v___x_1165_ = l_Lean_Expr_getRevArg_x21(v_fst_1144_, v___x_1164_);
v___x_1166_ = lean_array_push(v_snd_1145_, v___x_1165_);
v___x_1167_ = lean_nat_add(v_fst_1140_, v___x_1163_);
lean_dec(v_fst_1140_);
v___x_1168_ = lean_nat_sub(v___x_1161_, v___x_1159_);
lean_dec(v___x_1161_);
v___x_1169_ = lean_nat_sub(v___x_1168_, v___x_1163_);
lean_dec(v___x_1168_);
v___x_1170_ = l_Lean_Expr_getRevArg_x21(v_fst_1144_, v___x_1169_);
lean_dec(v_fst_1144_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 1, v___x_1166_);
lean_ctor_set(v___x_1147_, 0, v___x_1170_);
v___x_1172_ = v___x_1147_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___x_1166_);
v___x_1172_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
lean_object* v___x_1174_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 1, v___x_1172_);
lean_ctor_set(v___x_1142_, 0, v___x_1167_);
v___x_1174_ = v___x_1142_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v___x_1172_);
v___x_1174_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
v_a_1137_ = v___x_1174_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg___boxed(lean_object* v_a_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg(v_a_1181_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
return v_res_1183_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1(lean_object* v_letMutsTuple_1184_, lean_object* v___x_1185_, uint8_t v___x_1186_, lean_object* v_fvarId_1187_){
_start:
{
lean_object* v___x_1188_; uint8_t v___x_1189_; 
v___x_1188_ = l_Lean_Expr_fvarId_x21(v_letMutsTuple_1184_);
v___x_1189_ = l_Lean_instBEqFVarId_beq(v_fvarId_1187_, v___x_1188_);
lean_dec(v___x_1188_);
if (v___x_1189_ == 0)
{
uint8_t v___x_1190_; 
v___x_1190_ = l_Lean_LocalContext_contains(v___x_1185_, v_fvarId_1187_);
return v___x_1190_;
}
else
{
return v___x_1186_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1___boxed(lean_object* v_letMutsTuple_1191_, lean_object* v___x_1192_, lean_object* v___x_1193_, lean_object* v_fvarId_1194_){
_start:
{
uint8_t v___x_8746__boxed_1195_; uint8_t v_res_1196_; lean_object* v_r_1197_; 
v___x_8746__boxed_1195_ = lean_unbox(v___x_1193_);
v_res_1196_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1(v_letMutsTuple_1191_, v___x_1192_, v___x_8746__boxed_1195_, v_fvarId_1194_);
lean_dec(v_fvarId_1194_);
lean_dec_ref(v___x_1192_);
lean_dec_ref(v_letMutsTuple_1191_);
v_r_1197_ = lean_box(v_res_1196_);
return v_r_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__0(lean_object* v_fst_1198_, lean_object* v_p_1199_){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
lean_inc(v_fst_1198_);
v___x_1200_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v_fst_1198_);
v___x_1201_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(v_fst_1198_, v___x_1200_, v_p_1199_);
return v___x_1201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1(lean_object* v_inv_1231_, lean_object* v___x_1232_, lean_object* v_xs_1233_, lean_object* v_letMuts_1234_, lean_object* v_as_1235_, size_t v_sz_1236_, size_t v_i_1237_, lean_object* v_b_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_a_1245_; uint8_t v___x_1250_; 
v___x_1250_ = lean_usize_dec_lt(v_i_1237_, v_sz_1236_);
if (v___x_1250_ == 0)
{
uint8_t v_tag_1251_; 
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1251_ = 0;
struct lean_results_1 _res = {v_b_1238_, v_tag_1251_};
return _res;
}
else
{
lean_object* v_snd_1252_; lean_object* v_fst_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1496_; 
v_snd_1252_ = lean_ctor_get(v_b_1238_, 1);
v_fst_1253_ = lean_ctor_get(v_b_1238_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v_b_1238_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1255_ = v_b_1238_;
v_isShared_1256_ = v_isSharedCheck_1496_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_snd_1252_);
lean_inc(v_fst_1253_);
lean_dec(v_b_1238_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1496_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v_fst_1257_; lean_object* v_snd_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1495_; 
v_fst_1257_ = lean_ctor_get(v_snd_1252_, 0);
v_snd_1258_ = lean_ctor_get(v_snd_1252_, 1);
v_isSharedCheck_1495_ = !lean_is_exclusive(v_snd_1252_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1260_ = v_snd_1252_;
v_isShared_1261_ = v_isSharedCheck_1495_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_snd_1258_);
lean_inc(v_fst_1257_);
lean_dec(v_snd_1252_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1495_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v_a_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; 
v___x_1271_ = lean_unsigned_to_nat(0u);
v___x_1272_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__8));
v___x_1273_ = lean_box(0);
v_a_1274_ = lean_array_uget_borrowed(v_as_1235_, v_i_1237_);
lean_inc(v_a_1274_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_1274_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
lean_object* v___y_1277_; uint8_t v___y_1278_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__0___redArg(v___y_1275_, v___y_1240_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v_prefixPoint_x3f_1281_; lean_object* v_suffixPoint_x3f_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
v___x_1279_ = l_Lean_Expr_consumeMData(v___y_1277_);
lean_dec(v___y_1277_);
lean_inc_ref(v___x_1279_);
v___x_1383_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___boxed), 6, 1);
lean_closure_set(v___x_1383_, 0, v___x_1279_);
lean_inc(v_a_1274_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(v_a_1274_, v___x_1383_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
if (v___y_1385_ == 0)
{
if (lean_obj_tag(v___y_1384_) == 1)
{
lean_object* v_val_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1491_; 
v_val_1386_ = lean_ctor_get(v___y_1384_, 0);
v_isSharedCheck_1491_ = !lean_is_exclusive(v___y_1384_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1388_ = v___y_1384_;
v_isShared_1389_ = v_isSharedCheck_1491_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_val_1386_);
lean_dec(v___y_1384_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1491_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v_snd_1390_; lean_object* v_fst_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1490_; 
v_snd_1390_ = lean_ctor_get(v_val_1386_, 1);
v_fst_1391_ = lean_ctor_get(v_val_1386_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v_val_1386_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1393_ = v_val_1386_;
v_isShared_1394_ = v_isSharedCheck_1490_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_snd_1390_);
lean_inc(v_fst_1391_);
lean_dec(v_val_1386_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1490_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v_fst_1395_; lean_object* v_snd_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1489_; 
v_fst_1395_ = lean_ctor_get(v_snd_1390_, 0);
v_snd_1396_ = lean_ctor_get(v_snd_1390_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_snd_1390_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1398_ = v_snd_1390_;
v_isShared_1399_ = v_isSharedCheck_1489_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_snd_1396_);
lean_inc(v_fst_1395_);
lean_dec(v_snd_1390_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1489_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v_prefixPoint_x3f_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___x_1459_; 
lean_inc(v_inv_1231_);
v___x_1459_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(v_snd_1396_, v_inv_1231_);
if (lean_obj_tag(v___x_1459_) == 0)
{
lean_object* v_invariantUse_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1488_; 
v_invariantUse_1460_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1462_ = v___x_1459_;
v_isShared_1463_ = v_isSharedCheck_1488_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_invariantUse_1460_);
lean_dec(v___x_1459_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1488_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v_conditionIdx_1464_; lean_object* v_cursorPrefix_1465_; lean_object* v_letMutsTuple_1466_; uint8_t v___x_1467_; 
v_conditionIdx_1464_ = lean_ctor_get(v_invariantUse_1460_, 0);
lean_inc(v_conditionIdx_1464_);
v_cursorPrefix_1465_ = lean_ctor_get(v_invariantUse_1460_, 1);
lean_inc_ref(v_cursorPrefix_1465_);
v_letMutsTuple_1466_ = lean_ctor_get(v_invariantUse_1460_, 4);
lean_inc_ref(v_letMutsTuple_1466_);
lean_dec_ref(v_invariantUse_1460_);
v___x_1467_ = lean_nat_dec_eq(v_conditionIdx_1464_, v___x_1271_);
lean_dec(v_conditionIdx_1464_);
if (v___x_1467_ == 0)
{
lean_object* v___x_1468_; lean_object* v___x_1469_; 
lean_dec_ref(v_letMutsTuple_1466_);
lean_dec_ref(v_cursorPrefix_1465_);
lean_del_object(v___x_1462_);
lean_del_object(v___x_1398_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_del_object(v___x_1393_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_del_object(v___x_1255_);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v_fst_1257_);
lean_ctor_set(v___x_1468_, 1, v_snd_1258_);
v___x_1469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1469_, 0, v_fst_1253_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v_a_1245_ = v___x_1469_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1470_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2));
v___x_1471_ = l_Lean_Expr_isAppOf(v_cursorPrefix_1465_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_dec_ref(v_letMutsTuple_1466_);
lean_dec_ref(v_cursorPrefix_1465_);
lean_del_object(v___x_1462_);
v_prefixPoint_x3f_1401_ = v_fst_1253_;
v___y_1402_ = v___y_1239_;
v___y_1403_ = v___y_1240_;
v___y_1404_ = v___y_1241_;
v___y_1405_ = v___y_1242_;
goto v___jp_1400_;
}
else
{
lean_object* v___x_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
lean_dec(v_fst_1253_);
v___x_1472_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__12));
lean_inc_ref(v_xs_1233_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_xs_1233_, v___x_1472_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
if (v___y_1474_ == 0)
{
lean_object* v___y_1475_; uint8_t v___y_1476_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_1473_, v_cursorPrefix_1465_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
lean_inc_ref(v_letMuts_1234_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_letMuts_1234_, v_letMutsTuple_1466_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1483_; 
lean_inc_n(v_fst_1391_, 3);
v___x_1479_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__0(v_fst_1391_, v___y_1477_);
v___x_1480_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__0(v_fst_1391_, v___y_1475_);
v___x_1481_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1481_, 0, v_fst_1391_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
lean_ctor_set(v___x_1481_, 2, v___x_1479_);
if (v_isShared_1463_ == 0)
{
lean_ctor_set_tag(v___x_1462_, 1);
lean_ctor_set(v___x_1462_, 0, v___x_1481_);
v___x_1483_ = v___x_1462_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1481_);
v___x_1483_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
v_prefixPoint_x3f_1401_ = v___x_1483_;
v___y_1402_ = v___y_1239_;
v___y_1403_ = v___y_1240_;
v___y_1404_ = v___y_1241_;
v___y_1405_ = v___y_1242_;
goto v___jp_1400_;
}
}
else
{
uint8_t v_tag_1485_; 
lean_dec(v___y_1475_);
lean_del_object(v___x_1462_);
lean_del_object(v___x_1398_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_del_object(v___x_1393_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1485_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1485_};
return _res;
}
}
else
{
uint8_t v_tag_1486_; 
lean_dec_ref(v_letMutsTuple_1466_);
lean_del_object(v___x_1462_);
lean_del_object(v___x_1398_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_del_object(v___x_1393_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1486_};
return _res;
}
}
else
{
uint8_t v_tag_1487_; 
lean_dec_ref(v_letMutsTuple_1466_);
lean_dec_ref(v_cursorPrefix_1465_);
lean_del_object(v___x_1462_);
lean_del_object(v___x_1398_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1395_);
lean_del_object(v___x_1393_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1487_ = 1;
struct lean_results_1 _res = {v___y_1473_, v_tag_1487_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1459_);
v_prefixPoint_x3f_1401_ = v_fst_1253_;
v___y_1402_ = v___y_1239_;
v___y_1403_ = v___y_1240_;
v___y_1404_ = v___y_1241_;
v___y_1405_ = v___y_1242_;
goto v___jp_1400_;
}
v___jp_1400_:
{
lean_object* v___x_1406_; 
lean_inc(v_inv_1231_);
v___x_1406_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse(v_fst_1395_, v_inv_1231_);
lean_dec(v_fst_1395_);
if (lean_obj_tag(v___x_1406_) == 0)
{
lean_object* v_invariantUse_1407_; lean_object* v_conditionIdx_1408_; lean_object* v_cursorSuffix_1409_; lean_object* v_letMutsTuple_1410_; uint8_t v___x_1411_; 
v_invariantUse_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc_ref(v_invariantUse_1407_);
lean_dec_ref_known(v___x_1406_, 1);
v_conditionIdx_1408_ = lean_ctor_get(v_invariantUse_1407_, 0);
lean_inc(v_conditionIdx_1408_);
v_cursorSuffix_1409_ = lean_ctor_get(v_invariantUse_1407_, 2);
lean_inc_ref(v_cursorSuffix_1409_);
v_letMutsTuple_1410_ = lean_ctor_get(v_invariantUse_1407_, 4);
lean_inc_ref(v_letMutsTuple_1410_);
lean_dec_ref(v_invariantUse_1407_);
v___x_1411_ = lean_nat_dec_eq(v_conditionIdx_1408_, v___x_1271_);
lean_dec(v_conditionIdx_1408_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1413_; 
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec_ref(v_cursorSuffix_1409_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_del_object(v___x_1255_);
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 1, v_snd_1258_);
lean_ctor_set(v___x_1398_, 0, v_fst_1257_);
v___x_1413_ = v___x_1398_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_fst_1257_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v_snd_1258_);
v___x_1413_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1415_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 1, v___x_1413_);
lean_ctor_set(v___x_1393_, 0, v_prefixPoint_x3f_1401_);
v___x_1415_ = v___x_1393_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_prefixPoint_x3f_1401_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v___x_1413_);
v___x_1415_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
v_a_1245_ = v___x_1415_;
goto v___jp_1244_;
}
}
}
else
{
lean_object* v___x_1418_; uint8_t v___x_1419_; 
lean_del_object(v___x_1398_);
lean_del_object(v___x_1393_);
v___x_1418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__2___closed__2));
v___x_1419_ = l_Lean_Expr_isAppOf(v_cursorSuffix_1409_, v___x_1418_);
if (v___x_1419_ == 0)
{
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec_ref(v_cursorSuffix_1409_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
v_prefixPoint_x3f_1281_ = v_prefixPoint_x3f_1401_;
v_suffixPoint_x3f_1282_ = v_fst_1257_;
v___y_1283_ = v___y_1402_;
v___y_1284_ = v___y_1403_;
v___y_1285_ = v___y_1404_;
v___y_1286_ = v___y_1405_;
goto v___jp_1280_;
}
else
{
uint8_t v___x_1420_; 
v___x_1420_ = l_Lean_Expr_isFVar(v_letMutsTuple_1410_);
if (v___x_1420_ == 0)
{
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec_ref(v_cursorSuffix_1409_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
v_prefixPoint_x3f_1281_ = v_prefixPoint_x3f_1401_;
v_suffixPoint_x3f_1282_ = v_fst_1257_;
v___y_1283_ = v___y_1402_;
v___y_1284_ = v___y_1403_;
v___y_1285_ = v___y_1404_;
v___y_1286_ = v___y_1405_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1421_; lean_object* v___f_1422_; lean_object* v___x_1423_; lean_object* v___y_1424_; uint8_t v___y_1425_; 
v___x_1421_ = lean_box(v___x_1411_);
lean_inc_ref(v___x_1232_);
lean_inc_ref(v_letMutsTuple_1410_);
v___f_1422_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1422_, 0, v_letMutsTuple_1410_);
lean_closure_set(v___f_1422_, 1, v___x_1232_);
lean_closure_set(v___f_1422_, 2, v___x_1421_);
v___x_1423_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__10));
lean_inc_ref(v_xs_1233_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_xs_1233_, v___x_1423_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1424_ = _res.v0;
v___y_1425_ = _res.v1;
}
if (v___y_1425_ == 0)
{
lean_object* v___y_1426_; uint8_t v___y_1427_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_1424_, v_cursorSuffix_1409_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1426_ = _res.v0;
v___y_1427_ = _res.v1;
}
if (v___y_1427_ == 0)
{
lean_object* v___x_1428_; lean_object* v___y_1429_; uint8_t v___y_1430_; 
v___x_1428_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept___boxed), 7, 2);
lean_closure_set(v___x_1428_, 0, v_snd_1396_);
lean_closure_set(v___x_1428_, 1, v___f_1422_);
lean_inc(v_a_1274_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn_spec__1___redArg(v_a_1274_, v___x_1428_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1429_ = _res.v0;
v___y_1430_ = _res.v1;
}
if (v___y_1430_ == 0)
{
lean_object* v___x_1431_; 
v___x_1431_ = l_Lean_Expr_replaceFVar(v___y_1429_, v_letMutsTuple_1410_, v_letMuts_1234_);
lean_dec(v___y_1429_);
if (lean_obj_tag(v_fst_1257_) == 1)
{
lean_object* v_val_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1450_; 
lean_dec(v___y_1426_);
lean_del_object(v___x_1388_);
v_val_1432_ = lean_ctor_get(v_fst_1257_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_fst_1257_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1434_ = v_fst_1257_;
v_isShared_1435_ = v_isSharedCheck_1450_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_val_1432_);
lean_dec(v_fst_1257_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1450_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v_lvl_1436_; lean_object* v_cursorPred_1437_; lean_object* v_letMutsPred_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1449_; 
v_lvl_1436_ = lean_ctor_get(v_val_1432_, 0);
v_cursorPred_1437_ = lean_ctor_get(v_val_1432_, 1);
v_letMutsPred_1438_ = lean_ctor_get(v_val_1432_, 2);
v_isSharedCheck_1449_ = !lean_is_exclusive(v_val_1432_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1440_ = v_val_1432_;
v_isShared_1441_ = v_isSharedCheck_1449_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_letMutsPred_1438_);
lean_inc(v_cursorPred_1437_);
lean_inc(v_lvl_1436_);
lean_dec(v_val_1432_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1449_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1444_; 
v___x_1442_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd(v_fst_1391_, v_letMutsPred_1438_, v___x_1431_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 2, v___x_1442_);
v___x_1444_ = v___x_1440_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_lvl_1436_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v_cursorPred_1437_);
lean_ctor_set(v_reuseFailAlloc_1448_, 2, v___x_1442_);
v___x_1444_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
lean_object* v___x_1446_; 
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 0, v___x_1444_);
v___x_1446_ = v___x_1434_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v___x_1444_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
v_prefixPoint_x3f_1281_ = v_prefixPoint_x3f_1401_;
v_suffixPoint_x3f_1282_ = v___x_1446_;
v___y_1283_ = v___y_1402_;
v___y_1284_ = v___y_1403_;
v___y_1285_ = v___y_1404_;
v___y_1286_ = v___y_1405_;
goto v___jp_1280_;
}
}
}
}
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1454_; 
lean_dec(v_fst_1257_);
lean_inc(v_fst_1391_);
v___x_1451_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___lam__0(v_fst_1391_, v___y_1426_);
v___x_1452_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1452_, 0, v_fst_1391_);
lean_ctor_set(v___x_1452_, 1, v___x_1451_);
lean_ctor_set(v___x_1452_, 2, v___x_1431_);
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 0, v___x_1452_);
v___x_1454_ = v___x_1388_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
v_prefixPoint_x3f_1281_ = v_prefixPoint_x3f_1401_;
v_suffixPoint_x3f_1282_ = v___x_1454_;
v___y_1283_ = v___y_1402_;
v___y_1284_ = v___y_1403_;
v___y_1285_ = v___y_1404_;
v___y_1286_ = v___y_1405_;
goto v___jp_1280_;
}
}
}
else
{
uint8_t v_tag_1456_; 
lean_dec(v___y_1426_);
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec(v_prefixPoint_x3f_1401_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1429_, v_tag_1456_};
return _res;
}
}
else
{
uint8_t v_tag_1457_; 
lean_dec_ref(v___f_1422_);
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec(v_prefixPoint_x3f_1401_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1457_ = 1;
struct lean_results_1 _res = {v___y_1426_, v_tag_1457_};
return _res;
}
}
else
{
uint8_t v_tag_1458_; 
lean_dec_ref(v___f_1422_);
lean_dec_ref(v_letMutsTuple_1410_);
lean_dec_ref(v_cursorSuffix_1409_);
lean_dec(v_prefixPoint_x3f_1401_);
lean_dec(v_snd_1396_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1458_ = 1;
struct lean_results_1 _res = {v___y_1424_, v_tag_1458_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1406_);
lean_del_object(v___x_1398_);
lean_dec(v_snd_1396_);
lean_del_object(v___x_1393_);
lean_dec(v_fst_1391_);
lean_del_object(v___x_1388_);
v_prefixPoint_x3f_1281_ = v_prefixPoint_x3f_1401_;
v_suffixPoint_x3f_1282_ = v_fst_1257_;
v___y_1283_ = v___y_1402_;
v___y_1284_ = v___y_1403_;
v___y_1285_ = v___y_1404_;
v___y_1286_ = v___y_1405_;
goto v___jp_1280_;
}
}
}
}
}
}
else
{
lean_dec(v___y_1384_);
v_prefixPoint_x3f_1281_ = v_fst_1253_;
v_suffixPoint_x3f_1282_ = v_fst_1257_;
v___y_1283_ = v___y_1239_;
v___y_1284_ = v___y_1240_;
v___y_1285_ = v___y_1241_;
v___y_1286_ = v___y_1242_;
goto v___jp_1280_;
}
}
else
{
uint8_t v_tag_1492_; 
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec(v_fst_1253_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1492_ = 1;
struct lean_results_1 _res = {v___y_1384_, v_tag_1492_};
return _res;
}
v___jp_1280_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__1));
v___x_1288_ = lean_unsigned_to_nat(3u);
v___x_1289_ = l_Lean_Expr_isAppOfArity(v___x_1279_, v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
lean_dec_ref(v___x_1279_);
lean_del_object(v___x_1260_);
lean_del_object(v___x_1255_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v___x_1290_, 1, v_snd_1258_);
v___x_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1291_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
v_a_1245_ = v___x_1291_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1292_ = l_Lean_Expr_appFn_x21(v___x_1279_);
v___x_1293_ = l_Lean_Expr_appArg_x21(v___x_1292_);
lean_dec_ref(v___x_1292_);
v___x_1294_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__0___redArg___closed__1));
v___x_1295_ = l_Lean_Expr_isAppOfArity(v___x_1293_, v___x_1294_, v___x_1288_);
if (v___x_1295_ == 0)
{
lean_dec_ref(v___x_1293_);
lean_dec_ref(v___x_1279_);
v___y_1263_ = v_prefixPoint_x3f_1281_;
v___y_1264_ = v_suffixPoint_x3f_1282_;
goto v___jp_1262_;
}
else
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; uint8_t v___x_1303_; 
v___x_1296_ = lean_unsigned_to_nat(2u);
v___x_1297_ = l_Lean_Expr_getAppNumArgs(v___x_1293_);
v___x_1298_ = lean_nat_sub(v___x_1297_, v___x_1296_);
lean_dec(v___x_1297_);
v___x_1299_ = lean_unsigned_to_nat(1u);
v___x_1300_ = lean_nat_sub(v___x_1298_, v___x_1299_);
lean_dec(v___x_1298_);
v___x_1301_ = l_Lean_Expr_getRevArg_x21(v___x_1293_, v___x_1300_);
lean_dec_ref(v___x_1293_);
lean_inc(v_inv_1231_);
v___x_1302_ = l_Lean_mkMVar(v_inv_1231_);
v___x_1303_ = lean_expr_eqv(v___x_1301_, v___x_1302_);
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1301_);
if (v___x_1303_ == 0)
{
lean_dec_ref(v___x_1279_);
v___y_1263_ = v_prefixPoint_x3f_1281_;
v___y_1264_ = v_suffixPoint_x3f_1282_;
goto v___jp_1262_;
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___y_1307_; uint8_t v___y_1308_; 
lean_del_object(v___x_1260_);
lean_del_object(v___x_1255_);
v___x_1304_ = l_Lean_Expr_appArg_x21(v___x_1279_);
lean_dec_ref(v___x_1279_);
v___x_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
lean_ctor_set(v___x_1305_, 1, v___x_1272_);
v___x_1306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1271_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg(v___x_1306_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
lean_object* v_snd_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1380_; 
v_snd_1309_ = lean_ctor_get(v___y_1307_, 1);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___y_1307_);
if (v_isSharedCheck_1380_ == 0)
{
lean_object* v_unused_1381_; 
v_unused_1381_ = lean_ctor_get(v___y_1307_, 0);
lean_dec(v_unused_1381_);
v___x_1311_ = v___y_1307_;
v_isShared_1312_ = v_isSharedCheck_1380_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_snd_1309_);
lean_dec(v___y_1307_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1380_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v_fst_1313_; lean_object* v_snd_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1379_; 
v_fst_1313_ = lean_ctor_get(v_snd_1309_, 0);
v_snd_1314_ = lean_ctor_get(v_snd_1309_, 1);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_snd_1309_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1316_ = v_snd_1309_;
v_isShared_1317_ = v_isSharedCheck_1379_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_snd_1314_);
lean_inc(v_fst_1313_);
lean_dec(v_snd_1309_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1379_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_points_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v_points_1318_ = lean_ctor_get(v_snd_1258_, 0);
v___x_1319_ = lean_array_get_size(v_points_1318_);
v___x_1320_ = lean_array_get_size(v_snd_1314_);
v___x_1321_ = lean_nat_dec_lt(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1323_; 
lean_dec(v_snd_1314_);
lean_dec(v_fst_1313_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v_snd_1258_);
lean_ctor_set(v___x_1316_, 0, v_suffixPoint_x3f_1282_);
v___x_1323_ = v___x_1316_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v_snd_1258_);
v___x_1323_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_object* v___x_1325_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1323_);
lean_ctor_set(v___x_1311_, 0, v_prefixPoint_x3f_1281_);
v___x_1325_ = v___x_1311_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v___x_1323_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
v_a_1245_ = v___x_1325_;
goto v___jp_1244_;
}
}
}
else
{
lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1376_; 
v_isSharedCheck_1376_ = !lean_is_exclusive(v_snd_1258_);
if (v_isSharedCheck_1376_ == 0)
{
lean_object* v_unused_1377_; lean_object* v_unused_1378_; 
v_unused_1377_ = lean_ctor_get(v_snd_1258_, 1);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v_snd_1258_, 0);
lean_dec(v_unused_1378_);
v___x_1329_ = v_snd_1258_;
v_isShared_1330_ = v_isSharedCheck_1376_;
goto v_resetjp_1328_;
}
else
{
lean_dec(v_snd_1258_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1376_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1331_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__4));
v___x_1332_ = l_Lean_Expr_isConstOf(v_fst_1313_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__6));
v___x_1334_ = l_Lean_Expr_isAppOfArity(v_fst_1313_, v___x_1333_, v___x_1299_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; uint8_t v___x_1336_; 
v___x_1335_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__8));
v___x_1336_ = l_Lean_Expr_isAppOfArity(v_fst_1313_, v___x_1335_, v___x_1299_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1339_; 
v___x_1337_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1337_, 0, v_fst_1313_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1337_);
lean_ctor_set(v___x_1329_, 0, v_snd_1314_);
v___x_1339_ = v___x_1329_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_snd_1314_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1341_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___x_1339_);
lean_ctor_set(v___x_1316_, 0, v_suffixPoint_x3f_1282_);
v___x_1341_ = v___x_1316_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1343_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1341_);
lean_ctor_set(v___x_1311_, 0, v_prefixPoint_x3f_1281_);
v___x_1343_ = v___x_1311_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
v_a_1245_ = v___x_1343_;
goto v___jp_1244_;
}
}
}
}
else
{
lean_object* v___x_1347_; lean_object* v___x_1349_; 
lean_dec(v_fst_1313_);
v___x_1347_ = lean_box(2);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1347_);
lean_ctor_set(v___x_1329_, 0, v_snd_1314_);
v___x_1349_ = v___x_1329_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_snd_1314_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___x_1347_);
v___x_1349_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
lean_object* v___x_1351_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___x_1349_);
lean_ctor_set(v___x_1316_, 0, v_suffixPoint_x3f_1282_);
v___x_1351_ = v___x_1316_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___x_1349_);
v___x_1351_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1353_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1351_);
lean_ctor_set(v___x_1311_, 0, v_prefixPoint_x3f_1281_);
v___x_1353_ = v___x_1311_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
v_a_1245_ = v___x_1353_;
goto v___jp_1244_;
}
}
}
}
}
else
{
lean_object* v___x_1357_; lean_object* v___x_1359_; 
lean_dec(v_fst_1313_);
v___x_1357_ = lean_box(1);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1357_);
lean_ctor_set(v___x_1329_, 0, v_snd_1314_);
v___x_1359_ = v___x_1329_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_snd_1314_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v___x_1357_);
v___x_1359_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1361_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___x_1359_);
lean_ctor_set(v___x_1316_, 0, v_suffixPoint_x3f_1282_);
v___x_1361_ = v___x_1316_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v___x_1359_);
v___x_1361_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1363_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1361_);
lean_ctor_set(v___x_1311_, 0, v_prefixPoint_x3f_1281_);
v___x_1363_ = v___x_1311_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
v_a_1245_ = v___x_1363_;
goto v___jp_1244_;
}
}
}
}
}
else
{
lean_object* v___x_1368_; 
lean_dec(v_fst_1313_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1273_);
lean_ctor_set(v___x_1329_, 0, v_snd_1314_);
v___x_1368_ = v___x_1329_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_snd_1314_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v___x_1273_);
v___x_1368_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1370_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___x_1368_);
lean_ctor_set(v___x_1316_, 0, v_suffixPoint_x3f_1282_);
v___x_1370_ = v___x_1316_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_suffixPoint_x3f_1282_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
lean_object* v___x_1372_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1370_);
lean_ctor_set(v___x_1311_, 0, v_prefixPoint_x3f_1281_);
v___x_1372_ = v___x_1311_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_prefixPoint_x3f_1281_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v___x_1370_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
v_a_1245_ = v___x_1372_;
goto v___jp_1244_;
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
uint8_t v_tag_1382_; 
lean_dec(v_suffixPoint_x3f_1282_);
lean_dec(v_prefixPoint_x3f_1281_);
lean_dec(v_snd_1258_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1382_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1382_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1493_; 
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec(v_fst_1253_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1493_ = 1;
struct lean_results_1 _res = {v___y_1277_, v_tag_1493_};
return _res;
}
}
else
{
uint8_t v_tag_1494_; 
lean_del_object(v___x_1260_);
lean_dec(v_snd_1258_);
lean_dec(v_fst_1257_);
lean_del_object(v___x_1255_);
lean_dec(v_fst_1253_);
lean_dec_ref(v_letMuts_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v___x_1232_);
lean_dec(v_inv_1231_);
v_tag_1494_ = 1;
struct lean_results_1 _res = {v___y_1275_, v_tag_1494_};
return _res;
}
v___jp_1262_:
{
lean_object* v___x_1266_; 
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 0, v___y_1264_);
v___x_1266_ = v___x_1260_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v___y_1264_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v_snd_1258_);
v___x_1266_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1268_; 
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v___x_1266_);
lean_ctor_set(v___x_1255_, 0, v___y_1263_);
v___x_1268_ = v___x_1255_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___y_1263_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v___x_1266_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
v_a_1245_ = v___x_1268_;
goto v___jp_1244_;
}
}
}
}
}
}
v___jp_1244_:
{
size_t v___x_1246_; size_t v___x_1247_; 
v___x_1246_ = ((size_t)1ULL);
v___x_1247_ = lean_usize_add(v_i_1237_, v___x_1246_);
v_i_1237_ = v___x_1247_;
v_b_1238_ = v_a_1245_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___boxed(lean_object* v_inv_1497_, lean_object* v___x_1498_, lean_object* v_xs_1499_, lean_object* v_letMuts_1500_, lean_object* v_as_1501_, lean_object* v_sz_1502_, lean_object* v_i_1503_, lean_object* v_b_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
size_t v_sz_boxed_1510_; size_t v_i_boxed_1511_; lean_object* v_res_1512_; 
v_sz_boxed_1510_ = lean_unbox_usize(v_sz_1502_);
lean_dec(v_sz_1502_);
v_i_boxed_1511_ = lean_unbox_usize(v_i_1503_);
lean_dec(v_i_1503_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1(v_inv_1497_, v___x_1498_, v_xs_1499_, v_letMuts_1500_, v_as_1501_, v_sz_boxed_1510_, v_i_boxed_1511_, v_b_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
v_res_1512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1512_, 0, _res.v0);
}
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec_ref(v_as_1501_);
return v_res_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints(lean_object* v_vcs_1522_, lean_object* v_inv_1523_, lean_object* v_xs_1524_, lean_object* v_letMuts_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_){
_start:
{
lean_object* v_lctx_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; size_t v_sz_1534_; size_t v___x_1535_; lean_object* v___y_1536_; uint8_t v___y_1537_; 
v_lctx_1531_ = lean_ctor_get(v_a_1526_, 2);
v___x_1532_ = lean_box(0);
v___x_1533_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___closed__2));
v_sz_1534_ = lean_array_size(v_vcs_1522_);
v___x_1535_ = ((size_t)0ULL);
lean_inc_ref(v_lctx_1531_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1(v_inv_1523_, v_lctx_1531_, v_xs_1524_, v_letMuts_1525_, v_vcs_1522_, v_sz_1534_, v___x_1535_, v___x_1533_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
if (v___y_1537_ == 0)
{
lean_object* v_snd_1540_; lean_object* v_fst_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1568_; 
v_snd_1540_ = lean_ctor_get(v___y_1536_, 1);
v_fst_1541_ = lean_ctor_get(v___y_1536_, 0);
v_isSharedCheck_1568_ = !lean_is_exclusive(v___y_1536_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1543_ = v___y_1536_;
v_isShared_1544_ = v_isSharedCheck_1568_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_snd_1540_);
lean_inc(v_fst_1541_);
lean_dec(v___y_1536_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1568_;
goto v_resetjp_1542_;
}
v___jp_1538_:
{
uint8_t v_tag_1539_; 
v_tag_1539_ = 0;
struct lean_results_1 _res = {v___x_1532_, v_tag_1539_};
return _res;
}
v_resetjp_1542_:
{
if (!lean_is_scalar(v_fst_1541_))
{
lean_object* v_fst_1545_; 
v_fst_1545_ = lean_ctor_get(v_snd_1540_, 0);
lean_inc(v_fst_1545_);
if (!lean_is_scalar(v_fst_1545_))
{
lean_object* v_snd_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1566_; 
v_snd_1546_ = lean_ctor_get(v_snd_1540_, 1);
v_isSharedCheck_1566_ = !lean_is_exclusive(v_snd_1540_);
if (v_isSharedCheck_1566_ == 0)
{
lean_object* v_unused_1567_; 
v_unused_1567_ = lean_ctor_get(v_snd_1540_, 0);
lean_dec(v_unused_1567_);
v___x_1548_ = v_snd_1540_;
v_isShared_1549_ = v_isSharedCheck_1566_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_snd_1546_);
lean_dec(v_snd_1540_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1566_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v_val_1550_; lean_object* v_val_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1565_; 
v_val_1550_ = lean_ctor_get(v_fst_1541_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v_fst_1541_, 1);
v_val_1551_ = lean_ctor_get(v_fst_1545_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v_fst_1545_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1553_ = v_fst_1545_;
v_isShared_1554_ = v_isSharedCheck_1565_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_val_1551_);
lean_dec(v_fst_1545_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1565_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 0, v_val_1551_);
v___x_1556_ = v___x_1548_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_val_1551_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_snd_1546_);
v___x_1556_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1558_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 1, v___x_1556_);
lean_ctor_set(v___x_1543_, 0, v_val_1550_);
v___x_1558_ = v___x_1543_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_val_1550_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v___x_1556_);
v___x_1558_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1560_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 0, v___x_1558_);
v___x_1560_ = v___x_1553_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1558_);
v___x_1560_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
uint8_t v_tag_1561_; 
v_tag_1561_ = 0;
struct lean_results_1 _res = {v___x_1560_, v_tag_1561_};
return _res;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_fst_1541_, 1);
lean_del_object(v___x_1543_);
lean_dec(v_snd_1540_);
goto v___jp_1538_;
}
}
else
{
lean_del_object(v___x_1543_);
lean_dec(v_snd_1540_);
goto v___jp_1538_;
}
}
}
else
{
uint8_t v_tag_1569_; 
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1536_, v_tag_1569_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints___boxed(lean_object* v_vcs_1570_, lean_object* v_inv_1571_, lean_object* v_xs_1572_, lean_object* v_letMuts_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_){
_start:
{
lean_object* v_res_1579_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints(v_vcs_1570_, v_inv_1571_, v_xs_1572_, v_letMuts_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_);
v_res_1579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1579_, 0, _res.v0);
}
lean_dec(v_a_1577_);
lean_dec_ref(v_a_1576_);
lean_dec(v_a_1575_);
lean_dec_ref(v_a_1574_);
lean_dec_ref(v_vcs_1570_);
return v_res_1579_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0(lean_object* v_inst_1580_, lean_object* v_a_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___redArg(v_a_1581_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0___boxed(lean_object* v_inst_1589_, lean_object* v_a_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_){
_start:
{
lean_object* v_res_1596_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__0(v_inst_1589_, v_a_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
v_res_1596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1596_, 0, _res.v0);
}
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
return v_res_1596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar(lean_object* v_m_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_){
_start:
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_m_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
lean_object* v_userName_1605_; lean_object* v_lctx_1606_; lean_object* v_type_1607_; lean_object* v_localInstances_1608_; uint8_t v_kind_1609_; lean_object* v_numScopeArgs_1610_; lean_object* v___y_1611_; uint8_t v___y_1612_; 
v_userName_1605_ = lean_ctor_get(v___y_1603_, 0);
lean_inc(v_userName_1605_);
v_lctx_1606_ = lean_ctor_get(v___y_1603_, 1);
lean_inc_ref(v_lctx_1606_);
v_type_1607_ = lean_ctor_get(v___y_1603_, 2);
lean_inc_ref(v_type_1607_);
v_localInstances_1608_ = lean_ctor_get(v___y_1603_, 4);
lean_inc_ref(v_localInstances_1608_);
v_kind_1609_ = lean_ctor_get_uint8(v___y_1603_, sizeof(void*)*7);
v_numScopeArgs_1610_ = lean_ctor_get(v___y_1603_, 5);
lean_inc(v_numScopeArgs_1610_);
lean_dec(v___y_1603_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_1606_, v_localInstances_1608_, v_type_1607_, v_kind_1609_, v_userName_1605_, v_numScopeArgs_1610_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
if (v___y_1612_ == 0)
{
lean_object* v___x_1613_; uint8_t v_tag_1614_; 
v___x_1613_ = l_Lean_Expr_mvarId_x21(v___y_1611_);
lean_dec(v___y_1611_);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1613_, v_tag_1614_};
return _res;
}
else
{
uint8_t v_tag_1615_; 
v_tag_1615_ = 1;
struct lean_results_1 _res = {v___y_1611_, v_tag_1615_};
return _res;
}
}
else
{
uint8_t v_tag_1616_; 
v_tag_1616_ = 1;
struct lean_results_1 _res = {v___y_1603_, v_tag_1616_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar___boxed(lean_object* v_m_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_){
_start:
{
lean_object* v_res_1623_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar(v_m_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_);
v_res_1623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1623_, 0, _res.v0);
}
lean_dec(v_a_1621_);
lean_dec_ref(v_a_1620_);
lean_dec(v_a_1619_);
lean_dec_ref(v_a_1618_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(lean_object* v_e_1630_){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1657_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go___closed__1));
v___x_1658_ = lean_unsigned_to_nat(2u);
v___x_1659_ = l_Lean_Expr_isAppOfArity(v_e_1630_, v___x_1657_, v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1660_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkAnd___closed__1));
v___x_1661_ = lean_unsigned_to_nat(3u);
v___x_1662_ = l_Lean_Expr_isAppOfArity(v_e_1630_, v___x_1660_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr___closed__1));
v___x_1664_ = l_Lean_Expr_isAppOfArity(v_e_1630_, v___x_1663_, v___x_1661_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_revertFVarsInTypeExcept_spec__0___redArg___closed__1));
v___x_1666_ = l_Lean_Expr_isAppOfArity(v_e_1630_, v___x_1665_, v___x_1661_);
if (v___x_1666_ == 0)
{
goto v___jp_1631_;
}
else
{
lean_object* v___x_1667_; 
v___x_1667_ = l_Lean_Expr_appArg_x21(v_e_1630_);
if (lean_ptr_tag(v___x_1667_) == 6)
{
lean_object* v_binderName_1668_; lean_object* v_binderType_1669_; lean_object* v_body_1670_; uint8_t v_binderInfo_1671_; lean_object* v___x_1672_; 
lean_dec_ref(v_e_1630_);
v_binderName_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc(v_binderName_1668_);
v_binderType_1669_ = lean_ctor_get(v___x_1667_, 1);
lean_inc_ref(v_binderType_1669_);
v_body_1670_ = lean_ctor_get(v___x_1667_, 2);
lean_inc_ref(v_body_1670_);
v_binderInfo_1671_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___x_1667_, 3);
v___x_1672_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v_body_1670_);
if (!lean_is_scalar(v___x_1672_))
{
lean_object* v_val_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1690_; 
v_val_1673_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1675_ = v___x_1672_;
v_isShared_1676_ = v_isSharedCheck_1690_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_val_1673_);
lean_dec(v___x_1672_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1690_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v_fst_1677_; lean_object* v_snd_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1689_; 
v_fst_1677_ = lean_ctor_get(v_val_1673_, 0);
v_snd_1678_ = lean_ctor_get(v_val_1673_, 1);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_val_1673_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1680_ = v_val_1673_;
v_isShared_1681_ = v_isSharedCheck_1689_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_snd_1678_);
lean_inc(v_fst_1677_);
lean_dec(v_val_1673_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1689_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1682_; lean_object* v___x_1684_; 
v___x_1682_ = l_Lean_mkForall(v_binderName_1668_, v_binderInfo_1671_, v_binderType_1669_, v_snd_1678_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 1, v___x_1682_);
v___x_1684_ = v___x_1680_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_fst_1677_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v___x_1682_);
v___x_1684_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
lean_object* v___x_1686_; 
if (v_isShared_1676_ == 0)
{
lean_ctor_set(v___x_1675_, 0, v___x_1684_);
v___x_1686_ = v___x_1675_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(1, 1, 0);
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
}
else
{
lean_dec_ref(v_binderType_1669_);
lean_dec(v_binderName_1668_);
return v___x_1672_;
}
}
else
{
lean_dec_ref(v___x_1667_);
goto v___jp_1631_;
}
}
}
else
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = l_Lean_Expr_appFn_x21(v_e_1630_);
v___x_1692_ = l_Lean_Expr_appArg_x21(v___x_1691_);
lean_dec_ref(v___x_1691_);
v___x_1693_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v___x_1692_);
if (!lean_is_scalar(v___x_1693_))
{
lean_object* v_val_1694_; lean_object* v_snd_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v_val_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v___x_1693_, 1);
v_snd_1695_ = lean_ctor_get(v_val_1694_, 1);
lean_inc(v_snd_1695_);
lean_dec(v_val_1694_);
v___x_1696_ = l_Lean_Expr_appArg_x21(v_e_1630_);
lean_dec_ref(v_e_1630_);
v___x_1697_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v___x_1696_);
if (!lean_is_scalar(v___x_1697_))
{
lean_object* v_val_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1715_; 
v_val_1698_ = lean_ctor_get(v___x_1697_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1697_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1700_ = v___x_1697_;
v_isShared_1701_ = v_isSharedCheck_1715_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_val_1698_);
lean_dec(v___x_1697_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1715_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v_fst_1702_; lean_object* v_snd_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1714_; 
v_fst_1702_ = lean_ctor_get(v_val_1698_, 0);
v_snd_1703_ = lean_ctor_get(v_val_1698_, 1);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_val_1698_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1705_ = v_val_1698_;
v_isShared_1706_ = v_isSharedCheck_1714_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_snd_1703_);
lean_inc(v_fst_1702_);
lean_dec(v_val_1698_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1714_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1707_; lean_object* v___x_1709_; 
v___x_1707_ = l_Lean_mkOr(v_snd_1695_, v_snd_1703_);
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v___x_1707_);
v___x_1709_ = v___x_1705_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_fst_1702_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v___x_1707_);
v___x_1709_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
lean_object* v___x_1711_; 
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 0, v___x_1709_);
v___x_1711_ = v___x_1700_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___x_1709_);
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
lean_dec(v_snd_1695_);
return v___x_1697_;
}
}
else
{
lean_dec_ref(v_e_1630_);
return v___x_1693_;
}
}
}
else
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1716_ = l_Lean_Expr_appFn_x21(v_e_1630_);
v___x_1717_ = l_Lean_Expr_appArg_x21(v___x_1716_);
lean_dec_ref(v___x_1716_);
v___x_1718_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v___x_1717_);
if (!lean_is_scalar(v___x_1718_))
{
lean_object* v_val_1719_; lean_object* v_snd_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v_val_1719_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_val_1719_);
lean_dec_ref_known(v___x_1718_, 1);
v_snd_1720_ = lean_ctor_get(v_val_1719_, 1);
lean_inc(v_snd_1720_);
lean_dec(v_val_1719_);
v___x_1721_ = l_Lean_Expr_appArg_x21(v_e_1630_);
lean_dec_ref(v_e_1630_);
v___x_1722_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v___x_1721_);
if (!lean_is_scalar(v___x_1722_))
{
lean_object* v_val_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1740_; 
v_val_1723_ = lean_ctor_get(v___x_1722_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1725_ = v___x_1722_;
v_isShared_1726_ = v_isSharedCheck_1740_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_val_1723_);
lean_dec(v___x_1722_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1740_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v_fst_1727_; lean_object* v_snd_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1739_; 
v_fst_1727_ = lean_ctor_get(v_val_1723_, 0);
v_snd_1728_ = lean_ctor_get(v_val_1723_, 1);
v_isSharedCheck_1739_ = !lean_is_exclusive(v_val_1723_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1730_ = v_val_1723_;
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_snd_1728_);
lean_inc(v_fst_1727_);
lean_dec(v_val_1723_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1732_; lean_object* v___x_1734_; 
v___x_1732_ = l_Lean_mkAnd(v_snd_1720_, v_snd_1728_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 1, v___x_1732_);
v___x_1734_ = v___x_1730_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v_fst_1727_);
lean_ctor_set(v_reuseFailAlloc_1738_, 1, v___x_1732_);
v___x_1734_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
lean_object* v___x_1736_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v___x_1734_);
v___x_1736_ = v___x_1725_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
}
}
else
{
lean_dec(v_snd_1720_);
return v___x_1722_;
}
}
else
{
lean_dec_ref(v_e_1630_);
return v___x_1718_;
}
}
}
else
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1741_ = lean_box(0);
v___x_1742_ = l_Lean_Expr_getAppFn(v_e_1630_);
v___x_1743_ = l_Lean_Expr_constLevels_x21(v___x_1742_);
lean_dec_ref(v___x_1742_);
v___x_1744_ = lean_unsigned_to_nat(0u);
v___x_1745_ = l_List_get_x21Internal___redArg(v___x_1741_, v___x_1743_, v___x_1744_);
lean_dec(v___x_1743_);
v___x_1746_ = lean_unsigned_to_nat(1u);
v___x_1747_ = l_Lean_Expr_getAppNumArgs(v_e_1630_);
v___x_1748_ = lean_nat_sub(v___x_1747_, v___x_1746_);
lean_dec(v___x_1747_);
v___x_1749_ = lean_nat_sub(v___x_1748_, v___x_1746_);
lean_dec(v___x_1748_);
v___x_1750_ = l_Lean_Expr_getRevArg_x21(v_e_1630_, v___x_1749_);
lean_dec_ref(v_e_1630_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1745_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
v___x_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1751_);
return v___x_1752_;
}
v___jp_1631_:
{
if (lean_ptr_tag(v_e_1630_) == 8)
{
lean_object* v_declName_1632_; lean_object* v_type_1633_; lean_object* v_value_1634_; lean_object* v_body_1635_; uint8_t v_nondep_1636_; lean_object* v___x_1637_; 
v_declName_1632_ = lean_ctor_get(v_e_1630_, 0);
lean_inc(v_declName_1632_);
v_type_1633_ = lean_ctor_get(v_e_1630_, 1);
lean_inc_ref(v_type_1633_);
v_value_1634_ = lean_ctor_get(v_e_1630_, 2);
lean_inc_ref(v_value_1634_);
v_body_1635_ = lean_ctor_get(v_e_1630_, 3);
lean_inc_ref(v_body_1635_);
v_nondep_1636_ = lean_ctor_get_uint8(v_e_1630_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1630_, 4);
v___x_1637_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v_body_1635_);
if (!lean_is_scalar(v___x_1637_))
{
lean_object* v_val_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1655_; 
v_val_1638_ = lean_ctor_get(v___x_1637_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1637_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1640_ = v___x_1637_;
v_isShared_1641_ = v_isSharedCheck_1655_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_val_1638_);
lean_dec(v___x_1637_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1655_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v_fst_1642_; lean_object* v_snd_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1654_; 
v_fst_1642_ = lean_ctor_get(v_val_1638_, 0);
v_snd_1643_ = lean_ctor_get(v_val_1638_, 1);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_val_1638_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1645_ = v_val_1638_;
v_isShared_1646_ = v_isSharedCheck_1654_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_snd_1643_);
lean_inc(v_fst_1642_);
lean_dec(v_val_1638_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1654_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___x_1647_; lean_object* v___x_1649_; 
v___x_1647_ = l_Lean_Expr_letE___override(v_declName_1632_, v_type_1633_, v_value_1634_, v_snd_1643_, v_nondep_1636_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 1, v___x_1647_);
v___x_1649_ = v___x_1645_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_fst_1642_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1651_; 
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 0, v___x_1649_);
v___x_1651_ = v___x_1640_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1649_);
v___x_1651_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
return v___x_1651_;
}
}
}
}
}
else
{
lean_dec_ref(v_value_1634_);
lean_dec_ref(v_type_1633_);
lean_dec(v_declName_1632_);
return v___x_1637_;
}
}
else
{
lean_object* v___x_1656_; 
lean_dec_ref(v_e_1630_);
v___x_1656_ = lean_box(0);
return v___x_1656_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure(lean_object* v_e_1753_){
_start:
{
lean_object* v___x_1754_; 
lean_inc_ref(v_e_1753_);
v___x_1754_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure_go(v_e_1753_);
if (!lean_is_scalar(v___x_1754_))
{
lean_object* v_val_1755_; lean_object* v_fst_1756_; lean_object* v_snd_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
lean_dec_ref(v_e_1753_);
v_val_1755_ = lean_ctor_get(v___x_1754_, 0);
lean_inc(v_val_1755_);
lean_dec_ref_known(v___x_1754_, 1);
v_fst_1756_ = lean_ctor_get(v_val_1755_, 0);
lean_inc_n(v_fst_1756_, 2);
v_snd_1757_ = lean_ctor_get(v_val_1755_, 1);
lean_inc(v_snd_1757_);
lean_dec(v_val_1755_);
v___x_1758_ = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(v_fst_1756_);
v___x_1759_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(v_fst_1756_, v___x_1758_, v_snd_1757_);
return v___x_1759_;
}
else
{
return v_e_1753_;
}
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6(void){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Array_mkArray0___redArg();
return v___x_1770_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24(void){
_start:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1808_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__23));
v___x_1809_ = l_String_toRawSubstring_x27(v___x_1808_);
return v___x_1809_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__28));
v___x_1821_ = l_String_toRawSubstring_x27(v___x_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions(lean_object* v_handlers_1831_, lean_object* v_default_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_){
_start:
{
lean_object* v___x_1838_; lean_object* v_handlers_1839_; 
v___x_1838_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0));
v_handlers_1839_ = l_Lean_Syntax_SepArray_ofElems(v___x_1838_, v_handlers_1831_);
if (!lean_is_scalar(v_default_1832_))
{
lean_object* v_e_1930_; lean_object* v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v_e_1930_ = lean_ctor_get(v_default_1832_, 0);
lean_inc_ref(v_e_1930_);
lean_dec_ref_known(v_default_1832_, 1);
v___x_1931_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_e_1930_, v___x_1931_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_object* v_ref_1934_; uint8_t v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v_tag_1963_; 
v_ref_1934_ = lean_ctor_get(v_a_1835_, 2);
v___x_1935_ = 0;
v___x_1936_ = l_Lean_SourceInfo_fromRef(v_ref_1934_, v___x_1935_);
v___x_1937_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12));
v___x_1938_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13));
lean_inc_n(v___x_1936_, 11);
v___x_1939_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1936_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15));
v___x_1941_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17));
v___x_1942_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_1943_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18));
v___x_1944_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19));
v___x_1945_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1945_, 0, v___x_1936_);
lean_ctor_set(v___x_1945_, 1, v___x_1943_);
v___x_1946_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_1947_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_1948_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1936_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v___x_1949_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_1950_ = l_Array_append___redArg(v___x_1949_, v_handlers_1839_);
lean_dec_ref(v_handlers_1839_);
v___x_1951_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1936_);
lean_ctor_set(v___x_1951_, 1, v___x_1838_);
v___x_1952_ = lean_array_push(v___x_1950_, v___x_1951_);
v___x_1953_ = lean_array_push(v___x_1952_, v___y_1932_);
v___x_1954_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1936_);
lean_ctor_set(v___x_1954_, 1, v___x_1942_);
lean_ctor_set(v___x_1954_, 2, v___x_1953_);
v___x_1955_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_1956_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1936_);
lean_ctor_set(v___x_1956_, 1, v___x_1955_);
v___x_1957_ = l_Lean_Syntax_node3(v___x_1936_, v___x_1946_, v___x_1948_, v___x_1954_, v___x_1956_);
v___x_1958_ = l_Lean_Syntax_node2(v___x_1936_, v___x_1944_, v___x_1945_, v___x_1957_);
v___x_1959_ = l_Lean_Syntax_node1(v___x_1936_, v___x_1942_, v___x_1958_);
v___x_1960_ = l_Lean_Syntax_node1(v___x_1936_, v___x_1941_, v___x_1959_);
v___x_1961_ = l_Lean_Syntax_node1(v___x_1936_, v___x_1940_, v___x_1960_);
v___x_1962_ = l_Lean_Syntax_node2(v___x_1936_, v___x_1937_, v___x_1939_, v___x_1961_);
v_tag_1963_ = 0;
struct lean_results_1 _res = {v___x_1962_, v_tag_1963_};
return _res;
}
else
{
lean_dec_ref(v_handlers_1839_);
struct lean_results_1 _res = {v___y_1932_, v___y_1933_};
return _res;
}
}
else
switch(lean_unbox(v_default_1832_))
{
case 0:
{
lean_object* v_ref_1840_; uint8_t v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; uint8_t v_tag_1853_; 
v_ref_1840_ = lean_ctor_get(v_a_1835_, 2);
v___x_1841_ = 0;
v___x_1842_ = l_Lean_SourceInfo_fromRef(v_ref_1840_, v___x_1841_);
v___x_1843_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__2));
v___x_1844_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__3));
lean_inc_n(v___x_1842_, 3);
v___x_1845_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1842_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_1847_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_1848_ = l_Array_append___redArg(v___x_1847_, v_handlers_1839_);
lean_dec_ref(v_handlers_1839_);
v___x_1849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1842_);
lean_ctor_set(v___x_1849_, 1, v___x_1846_);
lean_ctor_set(v___x_1849_, 2, v___x_1848_);
v___x_1850_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_1851_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1842_);
lean_ctor_set(v___x_1851_, 1, v___x_1850_);
v___x_1852_ = l_Lean_Syntax_node3(v___x_1842_, v___x_1843_, v___x_1845_, v___x_1849_, v___x_1851_);
v_tag_1853_ = 0;
struct lean_results_1 _res = {v___x_1852_, v_tag_1853_};
return _res;
}
case 1:
{
lean_object* v_toCold_1854_; lean_object* v_ref_1855_; lean_object* v_quotContext_1856_; lean_object* v_currMacroScope_1857_; uint8_t v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
v_toCold_1854_ = lean_ctor_get(v_a_1835_, 0);
v_ref_1855_ = lean_ctor_get(v_a_1835_, 2);
v_quotContext_1856_ = lean_ctor_get(v_toCold_1854_, 8);
v_currMacroScope_1857_ = lean_ctor_get(v_toCold_1854_, 9);
v___x_1858_ = 0;
v___x_1859_ = l_Lean_SourceInfo_fromRef(v_ref_1855_, v___x_1858_);
v___x_1860_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12));
v___x_1861_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13));
lean_inc_n(v___x_1859_, 12);
v___x_1862_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1859_);
lean_ctor_set(v___x_1862_, 1, v___x_1861_);
v___x_1863_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15));
v___x_1864_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17));
v___x_1865_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_1866_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18));
v___x_1867_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19));
v___x_1868_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1859_);
lean_ctor_set(v___x_1868_, 1, v___x_1866_);
v___x_1869_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_1870_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_1871_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1859_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_1873_ = l_Array_append___redArg(v___x_1872_, v_handlers_1839_);
lean_dec_ref(v_handlers_1839_);
v___x_1874_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1859_);
lean_ctor_set(v___x_1874_, 1, v___x_1838_);
v___x_1875_ = lean_array_push(v___x_1873_, v___x_1874_);
v___x_1876_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__24);
v___x_1877_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__25));
lean_inc(v_currMacroScope_1857_);
lean_inc(v_quotContext_1856_);
v___x_1878_ = l_Lean_addMacroScope(v_quotContext_1856_, v___x_1877_, v_currMacroScope_1857_);
v___x_1879_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__27));
v___x_1880_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1859_);
lean_ctor_set(v___x_1880_, 1, v___x_1876_);
lean_ctor_set(v___x_1880_, 2, v___x_1878_);
lean_ctor_set(v___x_1880_, 3, v___x_1879_);
v___x_1881_ = lean_array_push(v___x_1875_, v___x_1880_);
v___x_1882_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1859_);
lean_ctor_set(v___x_1882_, 1, v___x_1865_);
lean_ctor_set(v___x_1882_, 2, v___x_1881_);
v___x_1883_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_1884_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1859_);
lean_ctor_set(v___x_1884_, 1, v___x_1883_);
v___x_1885_ = l_Lean_Syntax_node3(v___x_1859_, v___x_1869_, v___x_1871_, v___x_1882_, v___x_1884_);
v___x_1886_ = l_Lean_Syntax_node2(v___x_1859_, v___x_1867_, v___x_1868_, v___x_1885_);
v___x_1887_ = l_Lean_Syntax_node1(v___x_1859_, v___x_1865_, v___x_1886_);
v___x_1888_ = l_Lean_Syntax_node1(v___x_1859_, v___x_1864_, v___x_1887_);
v___x_1889_ = l_Lean_Syntax_node1(v___x_1859_, v___x_1863_, v___x_1888_);
v___x_1890_ = l_Lean_Syntax_node2(v___x_1859_, v___x_1860_, v___x_1862_, v___x_1889_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
case 2:
{
lean_object* v_toCold_1892_; lean_object* v_ref_1893_; lean_object* v_quotContext_1894_; lean_object* v_currMacroScope_1895_; uint8_t v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v_tag_1929_; 
v_toCold_1892_ = lean_ctor_get(v_a_1835_, 0);
v_ref_1893_ = lean_ctor_get(v_a_1835_, 2);
v_quotContext_1894_ = lean_ctor_get(v_toCold_1892_, 8);
v_currMacroScope_1895_ = lean_ctor_get(v_toCold_1892_, 9);
v___x_1896_ = 0;
v___x_1897_ = l_Lean_SourceInfo_fromRef(v_ref_1893_, v___x_1896_);
v___x_1898_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__12));
v___x_1899_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__13));
lean_inc_n(v___x_1897_, 12);
v___x_1900_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1897_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
v___x_1901_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__15));
v___x_1902_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__17));
v___x_1903_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_1904_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__18));
v___x_1905_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__19));
v___x_1906_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1897_);
lean_ctor_set(v___x_1906_, 1, v___x_1904_);
v___x_1907_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_1908_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_1909_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1897_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_1911_ = l_Array_append___redArg(v___x_1910_, v_handlers_1839_);
lean_dec_ref(v_handlers_1839_);
v___x_1912_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1897_);
lean_ctor_set(v___x_1912_, 1, v___x_1838_);
v___x_1913_ = lean_array_push(v___x_1911_, v___x_1912_);
v___x_1914_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29);
v___x_1915_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30));
lean_inc(v_currMacroScope_1895_);
lean_inc(v_quotContext_1894_);
v___x_1916_ = l_Lean_addMacroScope(v_quotContext_1894_, v___x_1915_, v_currMacroScope_1895_);
v___x_1917_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__32));
v___x_1918_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1897_);
lean_ctor_set(v___x_1918_, 1, v___x_1914_);
lean_ctor_set(v___x_1918_, 2, v___x_1916_);
lean_ctor_set(v___x_1918_, 3, v___x_1917_);
v___x_1919_ = lean_array_push(v___x_1913_, v___x_1918_);
v___x_1920_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1897_);
lean_ctor_set(v___x_1920_, 1, v___x_1903_);
lean_ctor_set(v___x_1920_, 2, v___x_1919_);
v___x_1921_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_1922_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1897_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = l_Lean_Syntax_node3(v___x_1897_, v___x_1907_, v___x_1909_, v___x_1920_, v___x_1922_);
v___x_1924_ = l_Lean_Syntax_node2(v___x_1897_, v___x_1905_, v___x_1906_, v___x_1923_);
v___x_1925_ = l_Lean_Syntax_node1(v___x_1897_, v___x_1903_, v___x_1924_);
v___x_1926_ = l_Lean_Syntax_node1(v___x_1897_, v___x_1902_, v___x_1925_);
v___x_1927_ = l_Lean_Syntax_node1(v___x_1897_, v___x_1901_, v___x_1926_);
v___x_1928_ = l_Lean_Syntax_node2(v___x_1897_, v___x_1898_, v___x_1900_, v___x_1927_);
v_tag_1929_ = 0;
struct lean_results_1 _res = {v___x_1928_, v_tag_1929_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___boxed(lean_object* v_handlers_1964_, lean_object* v_default_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_){
_start:
{
lean_object* v_res_1971_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions(v_handlers_1964_, v_default_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_);
v_res_1971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1971_, 0, _res.v0);
}
lean_dec(v_a_1969_);
lean_dec_ref(v_a_1968_);
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec_ref(v_handlers_1964_);
return v_res_1971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg(lean_object* v_e_1972_, lean_object* v___y_1973_){
_start:
{
uint8_t v___x_1975_; 
v___x_1975_ = l_Lean_Expr_hasMVar(v_e_1972_);
if (v___x_1975_ == 0)
{
uint8_t v_tag_1976_; 
v_tag_1976_ = 0;
struct lean_results_1 _res = {v_e_1972_, v_tag_1976_};
return _res;
}
else
{
lean_object* v___x_1977_; lean_object* v_mctx_1978_; lean_object* v___x_1979_; lean_object* v_fst_1980_; lean_object* v_snd_1981_; lean_object* v___x_1982_; lean_object* v_cache_1983_; lean_object* v_zetaDeltaFVarIds_1984_; lean_object* v_postponed_1985_; lean_object* v_diag_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1995_; 
v___x_1977_ = lean_st_ref_get(v___y_1973_);
v_mctx_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc_ref(v_mctx_1978_);
lean_dec(v___x_1977_);
v___x_1979_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1972_, v_mctx_1978_);
v_fst_1980_ = lean_ctor_get(v___x_1979_, 0);
lean_inc(v_fst_1980_);
v_snd_1981_ = lean_ctor_get(v___x_1979_, 1);
lean_inc(v_snd_1981_);
lean_dec_ref(v___x_1979_);
v___x_1982_ = lean_st_ref_take(v___y_1973_);
v_cache_1983_ = lean_ctor_get(v___x_1982_, 1);
v_zetaDeltaFVarIds_1984_ = lean_ctor_get(v___x_1982_, 2);
v_postponed_1985_ = lean_ctor_get(v___x_1982_, 3);
v_diag_1986_ = lean_ctor_get(v___x_1982_, 4);
v_isSharedCheck_1995_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_1995_ == 0)
{
lean_object* v_unused_1996_; 
v_unused_1996_ = lean_ctor_get(v___x_1982_, 0);
lean_dec(v_unused_1996_);
v___x_1988_ = v___x_1982_;
v_isShared_1989_ = v_isSharedCheck_1995_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_diag_1986_);
lean_inc(v_postponed_1985_);
lean_inc(v_zetaDeltaFVarIds_1984_);
lean_inc(v_cache_1983_);
lean_dec(v___x_1982_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1995_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 0, v_snd_1981_);
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_snd_1981_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_cache_1983_);
lean_ctor_set(v_reuseFailAlloc_1994_, 2, v_zetaDeltaFVarIds_1984_);
lean_ctor_set(v_reuseFailAlloc_1994_, 3, v_postponed_1985_);
lean_ctor_set(v_reuseFailAlloc_1994_, 4, v_diag_1986_);
v___x_1991_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
lean_object* v___x_1992_; uint8_t v_tag_1993_; 
v___x_1992_ = lean_st_ref_put(v___y_1973_, v___x_1991_);
v_tag_1993_ = 0;
struct lean_results_1 _res = {v_fst_1980_, v_tag_1993_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg___boxed(lean_object* v_e_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
lean_object* v_res_2000_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg(v_e_1997_, v___y_1998_);
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
lean_dec(v___y_1998_);
return v_res_2000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0(lean_object* v_e_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg(v_e_2001_, v___y_2007_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___boxed(lean_object* v_e_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0(v_e_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
return v_res_2023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0(lean_object* v_x_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_){
_start:
{
lean_object* v___x_2034_; 
lean_inc(v___y_2028_);
lean_inc_ref(v___y_2027_);
lean_inc(v___y_2026_);
lean_inc_ref(v___y_2025_);
v___x_2034_ = lean_apply_9(v_x_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2034_);
lean_dec_ref(v___x_2034_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0___boxed(lean_object* v_x_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_res_2045_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0(v_x_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_);
v_res_2045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2045_, 0, _res.v0);
}
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
return v_res_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg(lean_object* v_mvarId_2046_, lean_object* v_x_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v___f_2057_; lean_object* v___y_2058_; uint8_t v___y_2059_; 
lean_inc(v___y_2051_);
lean_inc_ref(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
v___f_2057_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2057_, 0, v_x_2047_);
lean_closure_set(v___f_2057_, 1, v___y_2048_);
lean_closure_set(v___f_2057_, 2, v___y_2049_);
lean_closure_set(v___f_2057_, 3, v___y_2050_);
lean_closure_set(v___f_2057_, 4, v___y_2051_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2046_, v___f_2057_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
v___y_2058_ = _res.v0;
v___y_2059_ = _res.v1;
}
if (v___y_2059_ == 0)
{
struct lean_results_1 _res = {v___y_2058_, v___y_2059_};
return _res;
}
else
{
uint8_t v_tag_2060_; 
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_2058_, v_tag_2060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg___boxed(lean_object* v_mvarId_2061_, lean_object* v_x_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
lean_object* v_res_2072_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg(v_mvarId_2061_, v_x_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_);
v_res_2072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2072_, 0, _res.v0);
}
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
return v_res_2072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5(lean_object* v_00_u03b1_2073_, lean_object* v_mvarId_2074_, lean_object* v_x_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg(v_mvarId_2074_, v_x_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___boxed(lean_object* v_00_u03b1_2087_, lean_object* v_mvarId_2088_, lean_object* v_x_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_){
_start:
{
lean_object* v_res_2099_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5(v_00_u03b1_2087_, v_mvarId_2088_, v_x_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2093_);
lean_dec_ref(v___y_2092_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0(lean_object* v_a_2100_, lean_object* v_inv_2101_, lean_object* v_xs_2102_, uint8_t v___x_2103_, lean_object* v___x_2104_, lean_object* v_letMuts_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
lean_object* v___y_2115_; uint8_t v___y_2116_; 
lean_inc_ref(v_letMuts_2105_);
lean_inc_ref(v_xs_2102_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints(v_a_2100_, v_inv_2101_, v_xs_2102_, v_letMuts_2105_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
if (lean_obj_tag(v___y_2115_) == 1)
{
lean_object* v_val_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2164_; 
v_val_2117_ = lean_ctor_get(v___y_2115_, 0);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___y_2115_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2119_ = v___y_2115_;
v_isShared_2120_ = v_isSharedCheck_2164_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_val_2117_);
lean_dec(v___y_2115_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2164_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v_snd_2121_; lean_object* v_fst_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2163_; 
v_snd_2121_ = lean_ctor_get(v_val_2117_, 1);
v_fst_2122_ = lean_ctor_get(v_val_2117_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v_val_2117_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2124_ = v_val_2117_;
v_isShared_2125_ = v_isSharedCheck_2163_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_snd_2121_);
lean_inc(v_fst_2122_);
lean_dec(v_val_2117_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2163_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v_fst_2126_; lean_object* v_snd_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2162_; 
v_fst_2126_ = lean_ctor_get(v_snd_2121_, 0);
v_snd_2127_ = lean_ctor_get(v_snd_2121_, 1);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_snd_2121_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2129_ = v_snd_2121_;
v_isShared_2130_ = v_isSharedCheck_2162_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_snd_2127_);
lean_inc(v_fst_2126_);
lean_dec(v_snd_2121_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2162_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v_lvl_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; uint8_t v___x_2141_; lean_object* v___y_2142_; uint8_t v___y_2143_; 
v_lvl_2131_ = lean_ctor_get(v_fst_2122_, 0);
lean_inc(v_lvl_2131_);
v___x_2132_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SuccessPoint_clause(v_fst_2122_);
lean_inc(v_fst_2126_);
v___x_2133_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SuccessPoint_clause(v_fst_2126_);
v___x_2134_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_SPredNil_mkOr(v_lvl_2131_, v___x_2132_, v___x_2133_);
v___x_2135_ = lean_unsigned_to_nat(2u);
v___x_2136_ = lean_mk_empty_array_with_capacity(v___x_2135_);
v___x_2137_ = lean_array_push(v___x_2136_, v_xs_2102_);
lean_inc_ref(v_letMuts_2105_);
v___x_2138_ = lean_array_push(v___x_2137_, v_letMuts_2105_);
v___x_2139_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure(v___x_2134_);
v___x_2140_ = 0;
v___x_2141_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2138_, v___x_2139_, v___x_2140_, v___x_2103_, v___x_2140_, v___x_2103_, v___x_2141_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
lean_dec_ref(v___x_2138_);
if (v___y_2143_ == 0)
{
lean_object* v_letMutsPred_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; 
v_letMutsPred_2144_ = lean_ctor_get(v_fst_2126_, 2);
lean_inc_ref(v_letMutsPred_2144_);
lean_dec(v_fst_2126_);
v___x_2145_ = lean_mk_empty_array_with_capacity(v___x_2104_);
v___x_2146_ = lean_array_push(v___x_2145_, v_letMuts_2105_);
v___x_2147_ = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_tryHoistPure(v_letMutsPred_2144_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2146_, v___x_2147_, v___x_2140_, v___x_2103_, v___x_2140_, v___x_2103_, v___x_2141_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v___y_2148_ = _res.v0;
v___y_2149_ = _res.v1;
}
lean_dec_ref(v___x_2146_);
if (v___y_2149_ == 0)
{
lean_object* v___x_2151_; 
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v___y_2148_);
v___x_2151_ = v___x_2129_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___y_2148_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_snd_2127_);
v___x_2151_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
lean_object* v___x_2153_; 
if (v_isShared_2125_ == 0)
{
lean_ctor_set(v___x_2124_, 1, v___x_2151_);
lean_ctor_set(v___x_2124_, 0, v___y_2142_);
v___x_2153_ = v___x_2124_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___y_2142_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v___x_2151_);
v___x_2153_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
lean_object* v___x_2155_; 
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 0, v___x_2153_);
v___x_2155_ = v___x_2119_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2153_);
v___x_2155_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
uint8_t v_tag_2156_; 
v_tag_2156_ = 0;
struct lean_results_1 _res = {v___x_2155_, v_tag_2156_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2160_; 
lean_dec(v___y_2142_);
lean_del_object(v___x_2129_);
lean_dec(v_snd_2127_);
lean_del_object(v___x_2124_);
lean_del_object(v___x_2119_);
v_tag_2160_ = 1;
struct lean_results_1 _res = {v___y_2148_, v_tag_2160_};
return _res;
}
}
else
{
uint8_t v_tag_2161_; 
lean_del_object(v___x_2129_);
lean_dec(v_snd_2127_);
lean_dec(v_fst_2126_);
lean_del_object(v___x_2124_);
lean_del_object(v___x_2119_);
lean_dec_ref(v_letMuts_2105_);
v_tag_2161_ = 1;
struct lean_results_1 _res = {v___y_2142_, v_tag_2161_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2165_; uint8_t v_tag_2166_; 
lean_dec(v___y_2115_);
lean_dec_ref(v_letMuts_2105_);
lean_dec_ref(v_xs_2102_);
v___x_2165_ = lean_box(0);
v_tag_2166_ = 0;
struct lean_results_1 _res = {v___x_2165_, v_tag_2166_};
return _res;
}
}
else
{
uint8_t v_tag_2167_; 
lean_dec_ref(v_letMuts_2105_);
lean_dec_ref(v_xs_2102_);
v_tag_2167_ = 1;
struct lean_results_1 _res = {v___y_2115_, v_tag_2167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0___boxed(lean_object* v_a_2168_, lean_object* v_inv_2169_, lean_object* v_xs_2170_, lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v_letMuts_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_){
_start:
{
uint8_t v___x_70743__boxed_2183_; lean_object* v_res_2184_; 
v___x_70743__boxed_2183_ = lean_unbox(v___x_2171_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0(v_a_2168_, v_inv_2169_, v_xs_2170_, v___x_70743__boxed_2183_, v___x_2172_, v_letMuts_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_);
v_res_2184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2184_, 0, _res.v0);
}
lean_dec(v___y_2181_);
lean_dec_ref(v___y_2180_);
lean_dec(v___y_2179_);
lean_dec_ref(v___y_2178_);
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___x_2172_);
lean_dec_ref(v_a_2168_);
return v_res_2184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0(lean_object* v_k_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v_b_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v___x_2196_; 
lean_inc(v___y_2194_);
lean_inc_ref(v___y_2193_);
lean_inc(v___y_2192_);
lean_inc_ref(v___y_2191_);
lean_inc(v___y_2189_);
lean_inc_ref(v___y_2188_);
lean_inc(v___y_2187_);
lean_inc_ref(v___y_2186_);
v___x_2196_ = lean_apply_10(v_k_2185_, v_b_2190_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2196_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2196_);
lean_dec_ref(v___x_2196_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v_b_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v_res_2208_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0(v_k_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v_b_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_);
v_res_2208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2208_, 0, _res.v0);
}
lean_dec(v___y_2206_);
lean_dec_ref(v___y_2205_);
lean_dec(v___y_2204_);
lean_dec_ref(v___y_2203_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
return v_res_2208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg(lean_object* v_name_2209_, uint8_t v_bi_2210_, lean_object* v_type_2211_, lean_object* v_k_2212_, uint8_t v_kind_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v___f_2223_; lean_object* v___y_2224_; uint8_t v___y_2225_; 
lean_inc(v___y_2217_);
lean_inc_ref(v___y_2216_);
lean_inc(v___y_2215_);
lean_inc_ref(v___y_2214_);
v___f_2223_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2223_, 0, v_k_2212_);
lean_closure_set(v___f_2223_, 1, v___y_2214_);
lean_closure_set(v___f_2223_, 2, v___y_2215_);
lean_closure_set(v___f_2223_, 3, v___y_2216_);
lean_closure_set(v___f_2223_, 4, v___y_2217_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2209_, v_bi_2210_, v_type_2211_, v___f_2223_, v_kind_2213_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
v___y_2224_ = _res.v0;
v___y_2225_ = _res.v1;
}
if (v___y_2225_ == 0)
{
struct lean_results_1 _res = {v___y_2224_, v___y_2225_};
return _res;
}
else
{
uint8_t v_tag_2226_; 
v_tag_2226_ = 1;
struct lean_results_1 _res = {v___y_2224_, v_tag_2226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg___boxed(lean_object* v_name_2227_, lean_object* v_bi_2228_, lean_object* v_type_2229_, lean_object* v_k_2230_, lean_object* v_kind_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_){
_start:
{
uint8_t v_bi_boxed_2241_; uint8_t v_kind_boxed_2242_; lean_object* v_res_2243_; 
v_bi_boxed_2241_ = lean_unbox(v_bi_2228_);
v_kind_boxed_2242_ = lean_unbox(v_kind_2231_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg(v_name_2227_, v_bi_boxed_2241_, v_type_2229_, v_k_2230_, v_kind_boxed_2242_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_);
v_res_2243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2243_, 0, _res.v0);
}
lean_dec(v___y_2239_);
lean_dec_ref(v___y_2238_);
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
return v_res_2243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(lean_object* v_name_2244_, lean_object* v_type_2245_, lean_object* v_k_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
uint8_t v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = 0;
v___x_2257_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg(v_name_2244_, v___x_2256_, v_type_2245_, v_k_2246_, v___x_2257_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg___boxed(lean_object* v_name_2260_, lean_object* v_type_2261_, lean_object* v_k_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v_res_2272_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v_name_2260_, v_type_2261_, v_k_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_);
v_res_2272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2272_, 0, _res.v0);
}
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
lean_dec(v___y_2268_);
lean_dec_ref(v___y_2267_);
lean_dec(v___y_2266_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
return v_res_2272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1(lean_object* v_a_2276_, lean_object* v_inv_2277_, uint8_t v___x_2278_, lean_object* v___x_2279_, lean_object* v_arg_2280_, lean_object* v_xs_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v___x_2291_; lean_object* v___f_2292_; lean_object* v___x_2293_; 
v___x_2291_ = lean_box(v___x_2278_);
v___f_2292_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__0___boxed), 15, 5);
lean_closure_set(v___f_2292_, 0, v_a_2276_);
lean_closure_set(v___f_2292_, 1, v_inv_2277_);
lean_closure_set(v___f_2292_, 2, v_xs_2281_);
lean_closure_set(v___f_2292_, 3, v___x_2291_);
lean_closure_set(v___f_2292_, 4, v___x_2279_);
v___x_2293_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2293_, v_arg_2280_, v___f_2292_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___boxed(lean_object* v_a_2296_, lean_object* v_inv_2297_, lean_object* v___x_2298_, lean_object* v___x_2299_, lean_object* v_arg_2300_, lean_object* v_xs_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
uint8_t v___x_70993__boxed_2311_; lean_object* v_res_2312_; 
v___x_70993__boxed_2311_ = lean_unbox(v___x_2298_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1(v_a_2296_, v_inv_2297_, v___x_70993__boxed_2311_, v___x_2299_, v_arg_2300_, v_xs_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
return v_res_2312_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2(void){
_start:
{
lean_object* v___x_2316_; 
v___x_2316_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2316_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2317_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__2);
v___x_2318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2317_);
return v___x_2318_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4(void){
_start:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2319_ = lean_unsigned_to_nat(32u);
v___x_2320_ = lean_mk_empty_array_with_capacity(v___x_2319_);
v___x_2321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2321_, 0, v___x_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2(lean_object* v_fst_2322_, lean_object* v_xs_2323_, lean_object* v_fst_2324_, lean_object* v_r_2325_, lean_object* v___x_2326_, lean_object* v_fst_2327_, uint8_t v___x_2328_, lean_object* v___x_2329_, lean_object* v_letMuts_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v___y_2340_; uint8_t v___y_2341_; 
lean_inc_ref(v_fst_2322_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNone(v_fst_2322_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2340_ = _res.v0;
v___y_2341_ = _res.v1;
}
if (v___y_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; 
v___x_2342_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_classifyInvariantUse_spec__1___redArg___closed__2));
v___x_2343_ = lean_unsigned_to_nat(2u);
v___x_2344_ = lean_mk_empty_array_with_capacity(v___x_2343_);
lean_inc_ref(v___x_2344_);
v___x_2345_ = lean_array_push(v___x_2344_, v___y_2340_);
lean_inc_ref(v_letMuts_2330_);
v___x_2346_ = lean_array_push(v___x_2345_, v_letMuts_2330_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2342_, v___x_2346_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2347_ = _res.v0;
v___y_2348_ = _res.v1;
}
if (v___y_2348_ == 0)
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___y_2352_; uint8_t v___y_2353_; 
lean_inc_ref(v___x_2344_);
v___x_2349_ = lean_array_push(v___x_2344_, v_xs_2323_);
v___x_2350_ = lean_array_push(v___x_2349_, v___y_2347_);
v___x_2351_ = l_Lean_Expr_beta(v_fst_2324_, v___x_2350_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSome(v_fst_2322_, v_r_2325_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2352_ = _res.v0;
v___y_2353_ = _res.v1;
}
if (v___y_2353_ == 0)
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___y_2356_; uint8_t v___y_2357_; 
v___x_2354_ = lean_array_push(v___x_2344_, v___y_2352_);
v___x_2355_ = lean_array_push(v___x_2354_, v_letMuts_2330_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2342_, v___x_2355_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2356_ = _res.v0;
v___y_2357_ = _res.v1;
}
if (v___y_2357_ == 0)
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___y_2361_; uint8_t v___y_2362_; 
v___x_2358_ = lean_mk_empty_array_with_capacity(v___x_2326_);
lean_inc_ref(v___x_2358_);
v___x_2359_ = lean_array_push(v___x_2358_, v___y_2356_);
v___x_2360_ = l_Lean_Expr_beta(v_fst_2327_, v___x_2359_);
{
struct lean_results_1 _res = l_Lean_Meta_getSimpTheorems___redArg(v___y_2338_);
v___y_2361_ = _res.v0;
v___y_2362_ = _res.v1;
}
if (v___y_2362_ == 0)
{
lean_object* v___y_2363_; uint8_t v___y_2364_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v___y_2338_);
v___y_2363_ = _res.v0;
v___y_2364_ = _res.v1;
}
if (v___y_2364_ == 0)
{
lean_object* v___x_2365_; uint8_t v___x_2366_; uint8_t v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___y_2372_; uint8_t v___y_2373_; 
v___x_2365_ = lean_unsigned_to_nat(100000u);
v___x_2366_ = 0;
v___x_2367_ = 0;
v___x_2368_ = lean_box(0);
v___x_2369_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_2369_, 0, v___x_2365_);
lean_ctor_set(v___x_2369_, 1, v___x_2343_);
lean_ctor_set(v___x_2369_, 2, v___x_2368_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 1, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 2, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 3, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 4, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 5, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 6, v___x_2367_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 7, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 8, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 9, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 10, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 11, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 12, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 13, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 14, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 15, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 16, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 17, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 18, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 19, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 20, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 21, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 22, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 23, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 24, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 25, v___x_2328_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 26, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 27, v___x_2366_);
lean_ctor_set_uint8(v___x_2369_, sizeof(void*)*3 + 28, v___x_2366_);
v___x_2370_ = lean_array_push(v___x_2358_, v___y_2361_);
v___x_2371_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkContext___redArg(v___x_2369_, v___x_2370_, v___y_2363_, v___x_2371_, v___y_2335_, v___y_2337_, v___y_2338_);
v___y_2372_ = _res.v0;
v___y_2373_ = _res.v1;
}
if (v___y_2373_ == 0)
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; 
v___x_2374_ = lean_mk_empty_array_with_capacity(v___x_2329_);
v___x_2375_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Simp_SimprocsArray_add(v___x_2374_, v___x_2375_, v___x_2366_, v___y_2337_, v___y_2338_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; size_t v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___y_2387_; uint8_t v___y_2388_; 
v___x_2378_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__3);
lean_inc_n(v___x_2329_, 2);
v___x_2379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2378_);
lean_ctor_set(v___x_2379_, 1, v___x_2329_);
v___x_2380_ = lean_unsigned_to_nat(32u);
v___x_2381_ = lean_mk_empty_array_with_capacity(v___x_2380_);
v___x_2382_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___closed__4);
v___x_2383_ = ((size_t)5ULL);
v___x_2384_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2384_, 0, v___x_2382_);
lean_ctor_set(v___x_2384_, 1, v___x_2381_);
lean_ctor_set(v___x_2384_, 2, v___x_2329_);
lean_ctor_set(v___x_2384_, 3, v___x_2329_);
lean_ctor_set_usize(v___x_2384_, 4, v___x_2383_);
v___x_2385_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2378_);
lean_ctor_set(v___x_2385_, 1, v___x_2378_);
lean_ctor_set(v___x_2385_, 2, v___x_2378_);
lean_ctor_set(v___x_2385_, 3, v___x_2384_);
v___x_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2379_);
lean_ctor_set(v___x_2386_, 1, v___x_2385_);
lean_inc(v___y_2376_);
lean_inc(v___y_2372_);
{
struct lean_results_1 _res = l_Lean_Meta_simp(v___x_2351_, v___y_2372_, v___y_2376_, v___x_2368_, v___x_2386_, v___x_2366_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2387_ = _res.v0;
v___y_2388_ = _res.v1;
}
if (v___y_2388_ == 0)
{
lean_object* v_fst_2389_; lean_object* v___y_2390_; uint8_t v___y_2391_; 
v_fst_2389_ = lean_ctor_get(v___y_2387_, 0);
lean_inc(v_fst_2389_);
lean_dec(v___y_2387_);
{
struct lean_results_1 _res = l_Lean_Meta_simp(v___x_2360_, v___y_2372_, v___y_2376_, v___x_2368_, v___x_2386_, v___x_2366_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
lean_dec_ref_known(v___x_2386_, 2);
if (v___y_2391_ == 0)
{
lean_object* v_fst_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2409_; 
v_fst_2392_ = lean_ctor_get(v___y_2390_, 0);
v_isSharedCheck_2409_ = !lean_is_exclusive(v___y_2390_);
if (v_isSharedCheck_2409_ == 0)
{
lean_object* v_unused_2410_; 
v_unused_2410_ = lean_ctor_get(v___y_2390_, 1);
lean_dec(v_unused_2410_);
v___x_2394_ = v___y_2390_;
v_isShared_2395_ = v_isSharedCheck_2409_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_fst_2392_);
lean_dec(v___y_2390_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2409_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v_expr_2396_; lean_object* v___x_2397_; lean_object* v___y_2398_; uint8_t v___y_2399_; 
v_expr_2396_ = lean_ctor_get(v_fst_2389_, 0);
lean_inc_ref(v_expr_2396_);
lean_dec(v_fst_2389_);
v___x_2397_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_expr_2396_, v___x_2397_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
if (v___y_2399_ == 0)
{
lean_object* v_expr_2400_; lean_object* v___y_2401_; uint8_t v___y_2402_; 
v_expr_2400_ = lean_ctor_get(v_fst_2392_, 0);
lean_inc_ref(v_expr_2400_);
lean_dec(v_fst_2392_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_expr_2400_, v___x_2397_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
if (v___y_2402_ == 0)
{
lean_object* v___x_2404_; 
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 1, v___y_2401_);
lean_ctor_set(v___x_2394_, 0, v___y_2398_);
v___x_2404_ = v___x_2394_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___y_2398_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___y_2401_);
v___x_2404_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
uint8_t v_tag_2405_; 
v_tag_2405_ = 0;
struct lean_results_1 _res = {v___x_2404_, v_tag_2405_};
return _res;
}
}
else
{
uint8_t v_tag_2407_; 
lean_dec(v___y_2398_);
lean_del_object(v___x_2394_);
v_tag_2407_ = 1;
struct lean_results_1 _res = {v___y_2401_, v_tag_2407_};
return _res;
}
}
else
{
uint8_t v_tag_2408_; 
lean_del_object(v___x_2394_);
lean_dec(v_fst_2392_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2398_, v_tag_2408_};
return _res;
}
}
}
else
{
uint8_t v_tag_2411_; 
lean_dec(v_fst_2389_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2390_, v_tag_2411_};
return _res;
}
}
else
{
uint8_t v_tag_2412_; 
lean_dec_ref_known(v___x_2386_, 2);
lean_dec(v___y_2376_);
lean_dec(v___y_2372_);
lean_dec_ref(v___x_2360_);
v_tag_2412_ = 1;
struct lean_results_1 _res = {v___y_2387_, v_tag_2412_};
return _res;
}
}
else
{
uint8_t v_tag_2413_; 
lean_dec(v___y_2372_);
lean_dec_ref(v___x_2360_);
lean_dec_ref(v___x_2351_);
lean_dec(v___x_2329_);
v_tag_2413_ = 1;
struct lean_results_1 _res = {v___y_2376_, v_tag_2413_};
return _res;
}
}
else
{
uint8_t v_tag_2414_; 
lean_dec_ref(v___x_2360_);
lean_dec_ref(v___x_2351_);
lean_dec(v___x_2329_);
v_tag_2414_ = 1;
struct lean_results_1 _res = {v___y_2372_, v_tag_2414_};
return _res;
}
}
else
{
uint8_t v_tag_2415_; 
lean_dec(v___y_2361_);
lean_dec_ref(v___x_2360_);
lean_dec_ref(v___x_2358_);
lean_dec_ref(v___x_2351_);
lean_dec(v___x_2329_);
v_tag_2415_ = 1;
struct lean_results_1 _res = {v___y_2363_, v_tag_2415_};
return _res;
}
}
else
{
uint8_t v_tag_2416_; 
lean_dec_ref(v___x_2360_);
lean_dec_ref(v___x_2358_);
lean_dec_ref(v___x_2351_);
lean_dec(v___x_2329_);
v_tag_2416_ = 1;
struct lean_results_1 _res = {v___y_2361_, v_tag_2416_};
return _res;
}
}
else
{
uint8_t v_tag_2417_; 
lean_dec_ref(v___x_2351_);
lean_dec(v___x_2329_);
lean_dec_ref(v_fst_2327_);
v_tag_2417_ = 1;
struct lean_results_1 _res = {v___y_2356_, v_tag_2417_};
return _res;
}
}
else
{
uint8_t v_tag_2418_; 
lean_dec_ref(v___x_2351_);
lean_dec_ref(v___x_2344_);
lean_dec_ref(v_letMuts_2330_);
lean_dec(v___x_2329_);
lean_dec_ref(v_fst_2327_);
v_tag_2418_ = 1;
struct lean_results_1 _res = {v___y_2352_, v_tag_2418_};
return _res;
}
}
else
{
uint8_t v_tag_2419_; 
lean_dec_ref(v___x_2344_);
lean_dec_ref(v_letMuts_2330_);
lean_dec(v___x_2329_);
lean_dec_ref(v_fst_2327_);
lean_dec_ref(v_r_2325_);
lean_dec_ref(v_fst_2324_);
lean_dec_ref(v_xs_2323_);
lean_dec_ref(v_fst_2322_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2347_, v_tag_2419_};
return _res;
}
}
else
{
uint8_t v_tag_2420_; 
lean_dec_ref(v_letMuts_2330_);
lean_dec(v___x_2329_);
lean_dec_ref(v_fst_2327_);
lean_dec_ref(v_r_2325_);
lean_dec_ref(v_fst_2324_);
lean_dec_ref(v_xs_2323_);
lean_dec_ref(v_fst_2322_);
v_tag_2420_ = 1;
struct lean_results_1 _res = {v___y_2340_, v_tag_2420_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___boxed(lean_object** _args){
lean_object* v_fst_2421_ = _args[0];
lean_object* v_xs_2422_ = _args[1];
lean_object* v_fst_2423_ = _args[2];
lean_object* v_r_2424_ = _args[3];
lean_object* v___x_2425_ = _args[4];
lean_object* v_fst_2426_ = _args[5];
lean_object* v___x_2427_ = _args[6];
lean_object* v___x_2428_ = _args[7];
lean_object* v_letMuts_2429_ = _args[8];
lean_object* v___y_2430_ = _args[9];
lean_object* v___y_2431_ = _args[10];
lean_object* v___y_2432_ = _args[11];
lean_object* v___y_2433_ = _args[12];
lean_object* v___y_2434_ = _args[13];
lean_object* v___y_2435_ = _args[14];
lean_object* v___y_2436_ = _args[15];
lean_object* v___y_2437_ = _args[16];
lean_object* v___y_2438_ = _args[17];
_start:
{
uint8_t v___x_71108__boxed_2439_; lean_object* v_res_2440_; 
v___x_71108__boxed_2439_ = lean_unbox(v___x_2427_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2(v_fst_2421_, v_xs_2422_, v_fst_2423_, v_r_2424_, v___x_2425_, v_fst_2426_, v___x_71108__boxed_2439_, v___x_2428_, v_letMuts_2429_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
v_res_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2440_, 0, _res.v0);
}
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec_ref(v___y_2434_);
lean_dec(v___y_2433_);
lean_dec_ref(v___y_2432_);
lean_dec(v___y_2431_);
lean_dec_ref(v___y_2430_);
lean_dec(v___x_2425_);
return v_res_2440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3(lean_object* v_fst_2441_, lean_object* v_xs_2442_, lean_object* v_fst_2443_, lean_object* v___x_2444_, lean_object* v_fst_2445_, uint8_t v___x_2446_, lean_object* v___x_2447_, lean_object* v_snd_2448_, lean_object* v_r_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v___x_2459_; lean_object* v___f_2460_; lean_object* v___x_2461_; 
v___x_2459_ = lean_box(v___x_2446_);
v___f_2460_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__2___boxed), 18, 8);
lean_closure_set(v___f_2460_, 0, v_fst_2441_);
lean_closure_set(v___f_2460_, 1, v_xs_2442_);
lean_closure_set(v___f_2460_, 2, v_fst_2443_);
lean_closure_set(v___f_2460_, 3, v_r_2449_);
lean_closure_set(v___f_2460_, 4, v___x_2444_);
lean_closure_set(v___f_2460_, 5, v_fst_2445_);
lean_closure_set(v___f_2460_, 6, v___x_2459_);
lean_closure_set(v___f_2460_, 7, v___x_2447_);
v___x_2461_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2461_, v_snd_2448_, v___f_2460_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3___boxed(lean_object** _args){
lean_object* v_fst_2464_ = _args[0];
lean_object* v_xs_2465_ = _args[1];
lean_object* v_fst_2466_ = _args[2];
lean_object* v___x_2467_ = _args[3];
lean_object* v_fst_2468_ = _args[4];
lean_object* v___x_2469_ = _args[5];
lean_object* v___x_2470_ = _args[6];
lean_object* v_snd_2471_ = _args[7];
lean_object* v_r_2472_ = _args[8];
lean_object* v___y_2473_ = _args[9];
lean_object* v___y_2474_ = _args[10];
lean_object* v___y_2475_ = _args[11];
lean_object* v___y_2476_ = _args[12];
lean_object* v___y_2477_ = _args[13];
lean_object* v___y_2478_ = _args[14];
lean_object* v___y_2479_ = _args[15];
lean_object* v___y_2480_ = _args[16];
lean_object* v___y_2481_ = _args[17];
_start:
{
uint8_t v___x_71326__boxed_2482_; lean_object* v_res_2483_; 
v___x_71326__boxed_2482_ = lean_unbox(v___x_2469_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3(v_fst_2464_, v_xs_2465_, v_fst_2466_, v___x_2467_, v_fst_2468_, v___x_71326__boxed_2482_, v___x_2470_, v_snd_2471_, v_r_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_);
v_res_2483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2483_, 0, _res.v0);
}
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec(v___y_2476_);
lean_dec_ref(v___y_2475_);
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
return v_res_2483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4(lean_object* v_fst_2487_, lean_object* v_fst_2488_, lean_object* v___x_2489_, lean_object* v_fst_2490_, uint8_t v___x_2491_, lean_object* v___x_2492_, lean_object* v_snd_2493_, lean_object* v_xs_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
lean_object* v___x_2504_; lean_object* v___f_2505_; lean_object* v___x_2506_; 
v___x_2504_ = lean_box(v___x_2491_);
lean_inc_ref(v_fst_2487_);
v___f_2505_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__3___boxed), 18, 8);
lean_closure_set(v___f_2505_, 0, v_fst_2487_);
lean_closure_set(v___f_2505_, 1, v_xs_2494_);
lean_closure_set(v___f_2505_, 2, v_fst_2488_);
lean_closure_set(v___f_2505_, 3, v___x_2489_);
lean_closure_set(v___f_2505_, 4, v_fst_2490_);
lean_closure_set(v___f_2505_, 5, v___x_2504_);
lean_closure_set(v___f_2505_, 6, v___x_2492_);
lean_closure_set(v___f_2505_, 7, v_snd_2493_);
v___x_2506_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2506_, v_fst_2487_, v___f_2505_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___boxed(lean_object** _args){
lean_object* v_fst_2509_ = _args[0];
lean_object* v_fst_2510_ = _args[1];
lean_object* v___x_2511_ = _args[2];
lean_object* v_fst_2512_ = _args[3];
lean_object* v___x_2513_ = _args[4];
lean_object* v___x_2514_ = _args[5];
lean_object* v_snd_2515_ = _args[6];
lean_object* v_xs_2516_ = _args[7];
lean_object* v___y_2517_ = _args[8];
lean_object* v___y_2518_ = _args[9];
lean_object* v___y_2519_ = _args[10];
lean_object* v___y_2520_ = _args[11];
lean_object* v___y_2521_ = _args[12];
lean_object* v___y_2522_ = _args[13];
lean_object* v___y_2523_ = _args[14];
lean_object* v___y_2524_ = _args[15];
lean_object* v___y_2525_ = _args[16];
_start:
{
uint8_t v___x_71393__boxed_2526_; lean_object* v_res_2527_; 
v___x_71393__boxed_2526_ = lean_unbox(v___x_2513_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4(v_fst_2509_, v_fst_2510_, v___x_2511_, v_fst_2512_, v___x_71393__boxed_2526_, v___x_2514_, v_snd_2515_, v_xs_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_, v___y_2524_);
v_res_2527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2527_, 0, _res.v0);
}
lean_dec(v___y_2524_);
lean_dec_ref(v___y_2523_);
lean_dec(v___y_2522_);
lean_dec_ref(v___y_2521_);
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
return v_res_2527_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg(lean_object* v_as_2528_, size_t v_sz_2529_, size_t v_i_2530_, lean_object* v_b_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_){
_start:
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_usize_dec_lt(v_i_2530_, v_sz_2529_);
if (v___x_2537_ == 0)
{
uint8_t v_tag_2538_; 
v_tag_2538_ = 0;
struct lean_results_1 _res = {v_b_2531_, v_tag_2538_};
return _res;
}
else
{
lean_object* v___x_2539_; lean_object* v_a_2540_; lean_object* v___y_2541_; uint8_t v___y_2542_; 
v___x_2539_ = lean_box(1);
v_a_2540_ = lean_array_uget_borrowed(v_as_2528_, v_i_2530_);
lean_inc(v_a_2540_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_a_2540_, v___x_2539_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2541_ = _res.v0;
v___y_2542_ = _res.v1;
}
if (v___y_2542_ == 0)
{
lean_object* v___x_2543_; size_t v___x_2544_; size_t v___x_2545_; 
v___x_2543_ = lean_array_push(v_b_2531_, v___y_2541_);
v___x_2544_ = ((size_t)1ULL);
v___x_2545_ = lean_usize_add(v_i_2530_, v___x_2544_);
v_i_2530_ = v___x_2545_;
v_b_2531_ = v___x_2543_;
goto _start;
}
else
{
uint8_t v_tag_2548_; 
lean_dec_ref(v_b_2531_);
v_tag_2548_ = 1;
struct lean_results_1 _res = {v___y_2541_, v_tag_2548_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg___boxed(lean_object* v_as_2549_, lean_object* v_sz_2550_, lean_object* v_i_2551_, lean_object* v_b_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
size_t v_sz_boxed_2558_; size_t v_i_boxed_2559_; lean_object* v_res_2560_; 
v_sz_boxed_2558_ = lean_unbox_usize(v_sz_2550_);
lean_dec(v_sz_2550_);
v_i_boxed_2559_ = lean_unbox_usize(v_i_2551_);
lean_dec(v_i_2551_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg(v_as_2549_, v_sz_boxed_2558_, v_i_boxed_2559_, v_b_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2560_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec_ref(v_as_2549_);
return v_res_2560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5(lean_object* v_xs_2581_, lean_object* v_fst_2582_, lean_object* v_snd_2583_, lean_object* v___x_2584_, lean_object* v___x_2585_, lean_object* v___x_2586_, lean_object* v___x_2587_, lean_object* v___x_2588_, lean_object* v___x_2589_, lean_object* v___x_2590_, lean_object* v___x_2591_, lean_object* v_letMuts_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___y_2608_; uint8_t v___y_2609_; 
v___x_2602_ = lean_unsigned_to_nat(2u);
v___x_2603_ = lean_mk_empty_array_with_capacity(v___x_2602_);
v___x_2604_ = lean_array_push(v___x_2603_, v_xs_2581_);
v___x_2605_ = lean_array_push(v___x_2604_, v_letMuts_2592_);
v___x_2606_ = l_Lean_Expr_beta(v_fst_2582_, v___x_2605_);
v___x_2607_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v___x_2606_, v___x_2607_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
v___y_2608_ = _res.v0;
v___y_2609_ = _res.v1;
}
if (v___y_2609_ == 0)
{
lean_object* v_points_2610_; lean_object* v_default_2611_; lean_object* v___x_2613_; uint8_t v_isShared_2614_; uint8_t v_isSharedCheck_2734_; 
v_points_2610_ = lean_ctor_get(v_snd_2583_, 0);
v_default_2611_ = lean_ctor_get(v_snd_2583_, 1);
v_isSharedCheck_2734_ = !lean_is_exclusive(v_snd_2583_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2613_ = v_snd_2583_;
v_isShared_2614_ = v_isSharedCheck_2734_;
goto v_resetjp_2612_;
}
else
{
lean_inc(v_default_2611_);
lean_inc(v_points_2610_);
lean_dec(v_snd_2583_);
v___x_2613_ = lean_box(0);
v_isShared_2614_ = v_isSharedCheck_2734_;
goto v_resetjp_2612_;
}
v_resetjp_2612_:
{
uint8_t v___y_2616_; lean_object* v___x_2661_; uint8_t v___x_2662_; 
v___x_2661_ = lean_array_get_size(v_points_2610_);
v___x_2662_ = lean_nat_dec_eq(v___x_2661_, v___x_2589_);
if (v___x_2662_ == 0)
{
lean_dec_ref(v___x_2591_);
lean_dec_ref(v___x_2590_);
v___y_2616_ = v___x_2662_;
goto v___jp_2615_;
}
else
{
if (lean_obj_tag(v_default_2611_) == 3)
{
uint8_t v___x_2663_; 
lean_dec_ref(v___x_2591_);
lean_dec_ref(v___x_2590_);
v___x_2663_ = 0;
v___y_2616_ = v___x_2663_;
goto v___jp_2615_;
}
else
{
lean_del_object(v___x_2613_);
lean_dec_ref(v_points_2610_);
if (lean_obj_tag(v_default_2611_) == 2)
{
lean_object* v_toCold_2664_; lean_object* v_ref_2665_; lean_object* v_quotContext_2666_; lean_object* v_currMacroScope_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; uint8_t v_tag_2698_; 
v_toCold_2664_ = lean_ctor_get(v___y_2599_, 0);
v_ref_2665_ = lean_ctor_get(v___y_2599_, 2);
v_quotContext_2666_ = lean_ctor_get(v_toCold_2664_, 8);
v_currMacroScope_2667_ = lean_ctor_get(v_toCold_2664_, 9);
v___x_2668_ = 0;
v___x_2669_ = l_Lean_SourceInfo_fromRef(v_ref_2665_, v___x_2668_);
v___x_2670_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__5));
v___x_2671_ = l_Lean_Name_mkStr3(v___x_2590_, v___x_2591_, v___x_2670_);
v___x_2672_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7));
v___x_2673_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
lean_inc_n(v___x_2669_, 11);
v___x_2674_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2669_);
lean_ctor_set(v___x_2674_, 1, v___x_2672_);
lean_ctor_set(v___x_2674_, 2, v___x_2673_);
v___x_2675_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__8));
v___x_2676_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2669_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_2678_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_2679_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_2680_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2669_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v___x_2681_ = l_String_toRawSubstring_x27(v___x_2584_);
lean_inc_n(v_currMacroScope_2667_, 2);
lean_inc_n(v_quotContext_2666_, 2);
v___x_2682_ = l_Lean_addMacroScope(v_quotContext_2666_, v___x_2585_, v_currMacroScope_2667_);
v___x_2683_ = lean_box(0);
v___x_2684_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2684_, 0, v___x_2669_);
lean_ctor_set(v___x_2684_, 1, v___x_2681_);
lean_ctor_set(v___x_2684_, 2, v___x_2682_);
lean_ctor_set(v___x_2684_, 3, v___x_2683_);
v___x_2685_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0));
v___x_2686_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2669_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
v___x_2687_ = l_String_toRawSubstring_x27(v___x_2586_);
v___x_2688_ = l_Lean_addMacroScope(v_quotContext_2666_, v___x_2587_, v_currMacroScope_2667_);
v___x_2689_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2669_);
lean_ctor_set(v___x_2689_, 1, v___x_2687_);
lean_ctor_set(v___x_2689_, 2, v___x_2688_);
lean_ctor_set(v___x_2689_, 3, v___x_2683_);
v___x_2690_ = l_Lean_Syntax_node3(v___x_2669_, v___x_2677_, v___x_2684_, v___x_2686_, v___x_2689_);
v___x_2691_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_2692_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2669_);
lean_ctor_set(v___x_2692_, 1, v___x_2691_);
v___x_2693_ = l_Lean_Syntax_node3(v___x_2669_, v___x_2678_, v___x_2680_, v___x_2690_, v___x_2692_);
v___x_2694_ = l_Lean_Syntax_node1(v___x_2669_, v___x_2677_, v___x_2693_);
v___x_2695_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_2696_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2669_);
lean_ctor_set(v___x_2696_, 1, v___x_2695_);
v___x_2697_ = l_Lean_Syntax_node5(v___x_2669_, v___x_2671_, v___x_2674_, v___x_2676_, v___x_2694_, v___x_2696_, v___y_2608_);
v_tag_2698_ = 0;
struct lean_results_1 _res = {v___x_2697_, v_tag_2698_};
return _res;
}
else
{
lean_object* v_toCold_2699_; lean_object* v_ref_2700_; lean_object* v_quotContext_2701_; lean_object* v_currMacroScope_2702_; uint8_t v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; uint8_t v_tag_2733_; 
lean_dec(v_default_2611_);
v_toCold_2699_ = lean_ctor_get(v___y_2599_, 0);
v_ref_2700_ = lean_ctor_get(v___y_2599_, 2);
v_quotContext_2701_ = lean_ctor_get(v_toCold_2699_, 8);
v_currMacroScope_2702_ = lean_ctor_get(v_toCold_2699_, 9);
v___x_2703_ = 0;
v___x_2704_ = l_Lean_SourceInfo_fromRef(v_ref_2700_, v___x_2703_);
v___x_2705_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__9));
v___x_2706_ = l_Lean_Name_mkStr3(v___x_2590_, v___x_2591_, v___x_2705_);
v___x_2707_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7));
v___x_2708_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
lean_inc_n(v___x_2704_, 11);
v___x_2709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2704_);
lean_ctor_set(v___x_2709_, 1, v___x_2707_);
lean_ctor_set(v___x_2709_, 2, v___x_2708_);
v___x_2710_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__10));
v___x_2711_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2704_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
v___x_2712_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_2713_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_2714_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_2715_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2715_, 0, v___x_2704_);
lean_ctor_set(v___x_2715_, 1, v___x_2714_);
v___x_2716_ = l_String_toRawSubstring_x27(v___x_2584_);
lean_inc_n(v_currMacroScope_2702_, 2);
lean_inc_n(v_quotContext_2701_, 2);
v___x_2717_ = l_Lean_addMacroScope(v_quotContext_2701_, v___x_2585_, v_currMacroScope_2702_);
v___x_2718_ = lean_box(0);
v___x_2719_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2704_);
lean_ctor_set(v___x_2719_, 1, v___x_2716_);
lean_ctor_set(v___x_2719_, 2, v___x_2717_);
lean_ctor_set(v___x_2719_, 3, v___x_2718_);
v___x_2720_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0));
v___x_2721_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2704_);
lean_ctor_set(v___x_2721_, 1, v___x_2720_);
v___x_2722_ = l_String_toRawSubstring_x27(v___x_2586_);
v___x_2723_ = l_Lean_addMacroScope(v_quotContext_2701_, v___x_2587_, v_currMacroScope_2702_);
v___x_2724_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2724_, 0, v___x_2704_);
lean_ctor_set(v___x_2724_, 1, v___x_2722_);
lean_ctor_set(v___x_2724_, 2, v___x_2723_);
lean_ctor_set(v___x_2724_, 3, v___x_2718_);
v___x_2725_ = l_Lean_Syntax_node3(v___x_2704_, v___x_2712_, v___x_2719_, v___x_2721_, v___x_2724_);
v___x_2726_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_2727_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2727_, 0, v___x_2704_);
lean_ctor_set(v___x_2727_, 1, v___x_2726_);
v___x_2728_ = l_Lean_Syntax_node3(v___x_2704_, v___x_2713_, v___x_2715_, v___x_2725_, v___x_2727_);
v___x_2729_ = l_Lean_Syntax_node1(v___x_2704_, v___x_2712_, v___x_2728_);
v___x_2730_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_2731_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2704_);
lean_ctor_set(v___x_2731_, 1, v___x_2730_);
v___x_2732_ = l_Lean_Syntax_node5(v___x_2704_, v___x_2706_, v___x_2709_, v___x_2711_, v___x_2729_, v___x_2731_, v___y_2608_);
v_tag_2733_ = 0;
struct lean_results_1 _res = {v___x_2732_, v_tag_2733_};
return _res;
}
}
}
v___jp_2615_:
{
lean_object* v_toCold_2617_; lean_object* v_ref_2618_; lean_object* v_quotContext_2619_; lean_object* v_currMacroScope_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2625_; 
v_toCold_2617_ = lean_ctor_get(v___y_2599_, 0);
v_ref_2618_ = lean_ctor_get(v___y_2599_, 2);
v_quotContext_2619_ = lean_ctor_get(v_toCold_2617_, 8);
v_currMacroScope_2620_ = lean_ctor_get(v_toCold_2617_, 9);
v___x_2621_ = l_Lean_SourceInfo_fromRef(v_ref_2618_, v___y_2616_);
v___x_2622_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_2623_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
lean_inc(v___x_2621_);
if (v_isShared_2614_ == 0)
{
lean_ctor_set_tag(v___x_2613_, 2);
lean_ctor_set(v___x_2613_, 1, v___x_2622_);
lean_ctor_set(v___x_2613_, 0, v___x_2621_);
v___x_2625_ = v___x_2613_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v___x_2621_);
lean_ctor_set(v_reuseFailAlloc_2660_, 1, v___x_2622_);
v___x_2625_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; size_t v_sz_2653_; size_t v___x_2654_; lean_object* v___y_2655_; uint8_t v___y_2656_; 
v___x_2626_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_2627_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_2628_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_2629_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
lean_inc_n(v___x_2621_, 11);
v___x_2630_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2621_);
lean_ctor_set(v___x_2630_, 1, v___x_2629_);
v___x_2631_ = l_String_toRawSubstring_x27(v___x_2584_);
lean_inc_n(v_currMacroScope_2620_, 2);
lean_inc_n(v_quotContext_2619_, 2);
v___x_2632_ = l_Lean_addMacroScope(v_quotContext_2619_, v___x_2585_, v_currMacroScope_2620_);
v___x_2633_ = lean_box(0);
v___x_2634_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2621_);
lean_ctor_set(v___x_2634_, 1, v___x_2631_);
lean_ctor_set(v___x_2634_, 2, v___x_2632_);
lean_ctor_set(v___x_2634_, 3, v___x_2633_);
v___x_2635_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0));
v___x_2636_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2621_);
lean_ctor_set(v___x_2636_, 1, v___x_2635_);
v___x_2637_ = l_String_toRawSubstring_x27(v___x_2586_);
v___x_2638_ = l_Lean_addMacroScope(v_quotContext_2619_, v___x_2587_, v_currMacroScope_2620_);
v___x_2639_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2621_);
lean_ctor_set(v___x_2639_, 1, v___x_2637_);
lean_ctor_set(v___x_2639_, 2, v___x_2638_);
lean_ctor_set(v___x_2639_, 3, v___x_2633_);
v___x_2640_ = l_Lean_Syntax_node3(v___x_2621_, v___x_2627_, v___x_2634_, v___x_2636_, v___x_2639_);
v___x_2641_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_2642_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2621_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = l_Lean_Syntax_node3(v___x_2621_, v___x_2628_, v___x_2630_, v___x_2640_, v___x_2642_);
v___x_2644_ = l_Lean_Syntax_node1(v___x_2621_, v___x_2627_, v___x_2643_);
v___x_2645_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_2646_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2621_);
lean_ctor_set(v___x_2646_, 1, v___x_2627_);
lean_ctor_set(v___x_2646_, 2, v___x_2645_);
v___x_2647_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_2648_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2621_);
lean_ctor_set(v___x_2648_, 1, v___x_2647_);
v___x_2649_ = l_Lean_Syntax_node4(v___x_2621_, v___x_2626_, v___x_2644_, v___x_2646_, v___x_2648_, v___y_2608_);
v___x_2650_ = l_Lean_Syntax_node2(v___x_2621_, v___x_2623_, v___x_2625_, v___x_2649_);
v___x_2651_ = lean_mk_empty_array_with_capacity(v___x_2588_);
v___x_2652_ = lean_array_push(v___x_2651_, v___x_2650_);
v_sz_2653_ = lean_array_size(v_points_2610_);
v___x_2654_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg(v_points_2610_, v_sz_2653_, v___x_2654_, v___x_2652_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
v___y_2655_ = _res.v0;
v___y_2656_ = _res.v1;
}
lean_dec_ref(v_points_2610_);
if (v___y_2656_ == 0)
{
lean_object* v___y_2657_; uint8_t v___y_2658_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions(v___y_2655_, v_default_2611_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
lean_dec(v___y_2655_);
struct lean_results_1 _res = {v___y_2657_, v___y_2658_};
return _res;
}
else
{
uint8_t v_tag_2659_; 
lean_dec(v_default_2611_);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v___y_2655_, v_tag_2659_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2591_);
lean_dec_ref(v___x_2590_);
lean_dec(v___x_2587_);
lean_dec_ref(v___x_2586_);
lean_dec(v___x_2585_);
lean_dec_ref(v___x_2584_);
lean_dec_ref(v_snd_2583_);
struct lean_results_1 _res = {v___y_2608_, v___y_2609_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___boxed(lean_object** _args){
lean_object* v_xs_2735_ = _args[0];
lean_object* v_fst_2736_ = _args[1];
lean_object* v_snd_2737_ = _args[2];
lean_object* v___x_2738_ = _args[3];
lean_object* v___x_2739_ = _args[4];
lean_object* v___x_2740_ = _args[5];
lean_object* v___x_2741_ = _args[6];
lean_object* v___x_2742_ = _args[7];
lean_object* v___x_2743_ = _args[8];
lean_object* v___x_2744_ = _args[9];
lean_object* v___x_2745_ = _args[10];
lean_object* v_letMuts_2746_ = _args[11];
lean_object* v___y_2747_ = _args[12];
lean_object* v___y_2748_ = _args[13];
lean_object* v___y_2749_ = _args[14];
lean_object* v___y_2750_ = _args[15];
lean_object* v___y_2751_ = _args[16];
lean_object* v___y_2752_ = _args[17];
lean_object* v___y_2753_ = _args[18];
lean_object* v___y_2754_ = _args[19];
lean_object* v___y_2755_ = _args[20];
_start:
{
lean_object* v_res_2756_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5(v_xs_2735_, v_fst_2736_, v_snd_2737_, v___x_2738_, v___x_2739_, v___x_2740_, v___x_2741_, v___x_2742_, v___x_2743_, v___x_2744_, v___x_2745_, v_letMuts_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_);
v_res_2756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2756_, 0, _res.v0);
}
lean_dec(v___y_2754_);
lean_dec_ref(v___y_2753_);
lean_dec(v___y_2752_);
lean_dec_ref(v___y_2751_);
lean_dec(v___y_2750_);
lean_dec_ref(v___y_2749_);
lean_dec(v___y_2748_);
lean_dec_ref(v___y_2747_);
lean_dec(v___x_2743_);
lean_dec(v___x_2742_);
return v_res_2756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6(lean_object* v_fst_2757_, lean_object* v_snd_2758_, lean_object* v___x_2759_, lean_object* v___x_2760_, lean_object* v___x_2761_, lean_object* v___x_2762_, lean_object* v___x_2763_, lean_object* v___x_2764_, lean_object* v_arg_2765_, lean_object* v_xs_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_){
_start:
{
lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___f_2778_; 
v___x_2776_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0));
v___x_2777_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___f_2778_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___boxed), 21, 11);
lean_closure_set(v___f_2778_, 0, v_xs_2766_);
lean_closure_set(v___f_2778_, 1, v_fst_2757_);
lean_closure_set(v___f_2778_, 2, v_snd_2758_);
lean_closure_set(v___f_2778_, 3, v___x_2759_);
lean_closure_set(v___f_2778_, 4, v___x_2760_);
lean_closure_set(v___f_2778_, 5, v___x_2776_);
lean_closure_set(v___f_2778_, 6, v___x_2777_);
lean_closure_set(v___f_2778_, 7, v___x_2761_);
lean_closure_set(v___f_2778_, 8, v___x_2762_);
lean_closure_set(v___f_2778_, 9, v___x_2763_);
lean_closure_set(v___f_2778_, 10, v___x_2764_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2777_, v_arg_2765_, v___f_2778_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6___boxed(lean_object** _args){
lean_object* v_fst_2781_ = _args[0];
lean_object* v_snd_2782_ = _args[1];
lean_object* v___x_2783_ = _args[2];
lean_object* v___x_2784_ = _args[3];
lean_object* v___x_2785_ = _args[4];
lean_object* v___x_2786_ = _args[5];
lean_object* v___x_2787_ = _args[6];
lean_object* v___x_2788_ = _args[7];
lean_object* v_arg_2789_ = _args[8];
lean_object* v_xs_2790_ = _args[9];
lean_object* v___y_2791_ = _args[10];
lean_object* v___y_2792_ = _args[11];
lean_object* v___y_2793_ = _args[12];
lean_object* v___y_2794_ = _args[13];
lean_object* v___y_2795_ = _args[14];
lean_object* v___y_2796_ = _args[15];
lean_object* v___y_2797_ = _args[16];
lean_object* v___y_2798_ = _args[17];
lean_object* v___y_2799_ = _args[18];
_start:
{
lean_object* v_res_2800_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6(v_fst_2781_, v_snd_2782_, v___x_2783_, v___x_2784_, v___x_2785_, v___x_2786_, v___x_2787_, v___x_2788_, v_arg_2789_, v_xs_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v_res_2800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2800_, 0, _res.v0);
}
lean_dec(v___y_2798_);
lean_dec_ref(v___y_2797_);
lean_dec(v___y_2796_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
lean_dec(v___y_2792_);
lean_dec_ref(v___y_2791_);
return v_res_2800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg(lean_object* v_as_2801_, size_t v_sz_2802_, size_t v_i_2803_, lean_object* v_b_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
uint8_t v___x_2810_; 
v___x_2810_ = lean_usize_dec_lt(v_i_2803_, v_sz_2802_);
if (v___x_2810_ == 0)
{
uint8_t v_tag_2811_; 
v_tag_2811_ = 0;
struct lean_results_1 _res = {v_b_2804_, v_tag_2811_};
return _res;
}
else
{
lean_object* v_a_2812_; lean_object* v___x_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; 
v_a_2812_ = lean_array_uget_borrowed(v_as_2801_, v_i_2803_);
v___x_2813_ = lean_box(1);
lean_inc(v_a_2812_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_a_2812_, v___x_2813_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
v___y_2814_ = _res.v0;
v___y_2815_ = _res.v1;
}
if (v___y_2815_ == 0)
{
lean_object* v___x_2816_; size_t v___x_2817_; size_t v___x_2818_; 
v___x_2816_ = lean_array_push(v_b_2804_, v___y_2814_);
v___x_2817_ = ((size_t)1ULL);
v___x_2818_ = lean_usize_add(v_i_2803_, v___x_2817_);
v_i_2803_ = v___x_2818_;
v_b_2804_ = v___x_2816_;
goto _start;
}
else
{
uint8_t v_tag_2821_; 
lean_dec_ref(v_b_2804_);
v_tag_2821_ = 1;
struct lean_results_1 _res = {v___y_2814_, v_tag_2821_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg___boxed(lean_object* v_as_2822_, lean_object* v_sz_2823_, lean_object* v_i_2824_, lean_object* v_b_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_){
_start:
{
size_t v_sz_boxed_2831_; size_t v_i_boxed_2832_; lean_object* v_res_2833_; 
v_sz_boxed_2831_ = lean_unbox_usize(v_sz_2823_);
lean_dec(v_sz_2823_);
v_i_boxed_2832_ = lean_unbox_usize(v_i_2824_);
lean_dec(v_i_2824_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg(v_as_2822_, v_sz_boxed_2831_, v_i_boxed_2832_, v_b_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
v_res_2833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2833_, 0, _res.v0);
}
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec(v___y_2827_);
lean_dec_ref(v___y_2826_);
lean_dec_ref(v_as_2822_);
return v_res_2833_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3(void){
_start:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; 
v___x_2841_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__2));
v___x_2842_ = l_String_toRawSubstring_x27(v___x_2841_);
return v___x_2842_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9(void){
_start:
{
lean_object* v___x_2852_; lean_object* v___x_2853_; 
v___x_2852_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__8));
v___x_2853_ = l_String_toRawSubstring_x27(v___x_2852_);
return v___x_2853_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12(void){
_start:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
v___x_2857_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__0));
v___x_2858_ = l_String_toRawSubstring_x27(v___x_2857_);
return v___x_2858_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13(void){
_start:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__0));
v___x_2860_ = l_String_toRawSubstring_x27(v___x_2859_);
return v___x_2860_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16(void){
_start:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; 
v___x_2863_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__15));
v___x_2864_ = l_String_toRawSubstring_x27(v___x_2863_);
return v___x_2864_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19(void){
_start:
{
lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2868_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__18));
v___x_2869_ = l_String_toRawSubstring_x27(v___x_2868_);
return v___x_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7(lean_object* v___x_2879_, lean_object* v___x_2880_, lean_object* v___f_2881_, lean_object* v_a_2882_, lean_object* v_inv_2883_, lean_object* v_arg_2884_, lean_object* v___x_2885_, uint8_t v___x_2886_, lean_object* v___x_2887_, lean_object* v___x_2888_, lean_object* v___x_2889_, lean_object* v___x_2890_, lean_object* v___x_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
lean_object* v_a_2902_; lean_object* v___y_2905_; uint8_t v___y_2906_; 
lean_inc_ref(v___x_2880_);
lean_inc(v___x_2879_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2879_, v___x_2880_, v___f_2881_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2905_ = _res.v0;
v___y_2906_ = _res.v1;
}
if (v___y_2906_ == 0)
{
lean_object* v___y_2907_; uint8_t v___y_2908_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_hasEarlyReturn(v_a_2882_, v_inv_2883_, v_arg_2884_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2907_ = _res.v0;
v___y_2908_ = _res.v1;
}
if (v___y_2908_ == 0)
{
if (lean_obj_tag(v___y_2907_) == 1)
{
lean_object* v_val_2909_; lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_3376_; 
lean_dec_ref(v_arg_2884_);
v_val_2909_ = lean_ctor_get(v___y_2907_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v___y_2907_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_2911_ = v___y_2907_;
v_isShared_2912_ = v_isSharedCheck_3376_;
goto v_resetjp_2910_;
}
else
{
lean_inc(v_val_2909_);
lean_dec(v___y_2907_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_3376_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
if (lean_obj_tag(v___y_2905_) == 1)
{
lean_object* v_val_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_3298_; 
lean_del_object(v___x_2911_);
v_val_2913_ = lean_ctor_get(v___y_2905_, 0);
v_isSharedCheck_3298_ = !lean_is_exclusive(v___y_2905_);
if (v_isSharedCheck_3298_ == 0)
{
v___x_2915_ = v___y_2905_;
v_isShared_2916_ = v_isSharedCheck_3298_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_val_2913_);
lean_dec(v___y_2905_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_3298_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v_snd_2917_; lean_object* v_fst_2918_; lean_object* v_snd_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_3297_; 
v_snd_2917_ = lean_ctor_get(v_val_2913_, 1);
lean_inc(v_snd_2917_);
v_fst_2918_ = lean_ctor_get(v_val_2909_, 0);
v_snd_2919_ = lean_ctor_get(v_val_2909_, 1);
v_isSharedCheck_3297_ = !lean_is_exclusive(v_val_2909_);
if (v_isSharedCheck_3297_ == 0)
{
v___x_2921_ = v_val_2909_;
v_isShared_2922_ = v_isSharedCheck_3297_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_snd_2919_);
lean_inc(v_fst_2918_);
lean_dec(v_val_2909_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_3297_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v_fst_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_3295_; 
v_fst_2923_ = lean_ctor_get(v_val_2913_, 0);
v_isSharedCheck_3295_ = !lean_is_exclusive(v_val_2913_);
if (v_isSharedCheck_3295_ == 0)
{
lean_object* v_unused_3296_; 
v_unused_3296_ = lean_ctor_get(v_val_2913_, 1);
lean_dec(v_unused_3296_);
v___x_2925_ = v_val_2913_;
v_isShared_2926_ = v_isSharedCheck_3295_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_fst_2923_);
lean_dec(v_val_2913_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_3295_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v_fst_2927_; lean_object* v_snd_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_3294_; 
v_fst_2927_ = lean_ctor_get(v_snd_2917_, 0);
v_snd_2928_ = lean_ctor_get(v_snd_2917_, 1);
v_isSharedCheck_3294_ = !lean_is_exclusive(v_snd_2917_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_2930_ = v_snd_2917_;
v_isShared_2931_ = v_isSharedCheck_3294_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_snd_2928_);
lean_inc(v_fst_2927_);
lean_dec(v_snd_2917_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_3294_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v___x_2932_; lean_object* v___f_2933_; lean_object* v___y_2934_; uint8_t v___y_2935_; 
v___x_2932_ = lean_box(v___x_2886_);
lean_inc(v___x_2887_);
v___f_2933_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___boxed), 17, 7);
lean_closure_set(v___f_2933_, 0, v_fst_2918_);
lean_closure_set(v___f_2933_, 1, v_fst_2923_);
lean_closure_set(v___f_2933_, 2, v___x_2885_);
lean_closure_set(v___f_2933_, 3, v_fst_2927_);
lean_closure_set(v___f_2933_, 4, v___x_2932_);
lean_closure_set(v___f_2933_, 5, v___x_2887_);
lean_closure_set(v___f_2933_, 6, v_snd_2919_);
lean_inc(v___x_2879_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2879_, v___x_2880_, v___f_2933_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2934_ = _res.v0;
v___y_2935_ = _res.v1;
}
if (v___y_2935_ == 0)
{
lean_object* v_fst_2936_; lean_object* v_snd_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_3292_; 
v_fst_2936_ = lean_ctor_get(v___y_2934_, 0);
v_snd_2937_ = lean_ctor_get(v___y_2934_, 1);
v_isSharedCheck_3292_ = !lean_is_exclusive(v___y_2934_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_2939_ = v___y_2934_;
v_isShared_2940_ = v_isSharedCheck_3292_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_snd_2937_);
lean_inc(v_fst_2936_);
lean_dec(v___y_2934_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_3292_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v_points_2941_; lean_object* v_default_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_3291_; 
v_points_2941_ = lean_ctor_get(v_snd_2928_, 0);
v_default_2942_ = lean_ctor_get(v_snd_2928_, 1);
v_isSharedCheck_3291_ = !lean_is_exclusive(v_snd_2928_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_2944_ = v_snd_2928_;
v_isShared_2945_ = v_isSharedCheck_3291_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_default_2942_);
lean_inc(v_points_2941_);
lean_dec(v_snd_2928_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_3291_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = lean_array_get_size(v_points_2941_);
v___x_2947_ = lean_nat_dec_eq(v___x_2946_, v___x_2887_);
if (v___x_2947_ == 0)
{
lean_object* v___x_2948_; size_t v_sz_2949_; size_t v___x_2950_; lean_object* v___y_2951_; uint8_t v___y_2952_; 
v___x_2948_ = lean_mk_empty_array_with_capacity(v___x_2887_);
lean_dec(v___x_2887_);
v_sz_2949_ = lean_array_size(v_points_2941_);
v___x_2950_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg(v_points_2941_, v_sz_2949_, v___x_2950_, v___x_2948_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2951_ = _res.v0;
v___y_2952_ = _res.v1;
}
lean_dec_ref(v_points_2941_);
if (v___y_2952_ == 0)
{
lean_object* v___y_2953_; uint8_t v___y_2954_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions(v___y_2951_, v_default_2942_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2953_ = _res.v0;
v___y_2954_ = _res.v1;
}
lean_dec(v___y_2951_);
if (v___y_2954_ == 0)
{
lean_object* v_toCold_2955_; lean_object* v_ref_2956_; lean_object* v_quotContext_2957_; lean_object* v_currMacroScope_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2968_; 
v_toCold_2955_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_2955_);
v_ref_2956_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_2956_);
lean_dec_ref(v___y_2898_);
v_quotContext_2957_ = lean_ctor_get(v_toCold_2955_, 8);
lean_inc_n(v_quotContext_2957_, 2);
v_currMacroScope_2958_ = lean_ctor_get(v_toCold_2955_, 9);
lean_inc_n(v_currMacroScope_2958_, 2);
lean_dec_ref(v_toCold_2955_);
v___x_2959_ = l_Lean_SourceInfo_fromRef(v_ref_2956_, v___x_2947_);
lean_dec(v_ref_2956_);
v___x_2960_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1));
v___x_2961_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3);
v___x_2962_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4));
lean_inc_ref(v___x_2888_);
v___x_2963_ = l_Lean_Name_mkStr2(v___x_2888_, v___x_2962_);
v___x_2964_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_2963_, v_currMacroScope_2958_);
v___x_2965_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_2888_, v___x_2962_);
v___x_2966_ = lean_box(0);
lean_inc(v___x_2965_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set_tag(v___x_2944_, 1);
lean_ctor_set(v___x_2944_, 1, v___x_2966_);
lean_ctor_set(v___x_2944_, 0, v___x_2965_);
v___x_2968_ = v___x_2944_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_3033_, 1, v___x_2966_);
v___x_2968_ = v_reuseFailAlloc_3033_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2970_; 
if (v_isShared_2916_ == 0)
{
lean_ctor_set_tag(v___x_2915_, 0);
lean_ctor_set(v___x_2915_, 0, v___x_2965_);
v___x_2970_ = v___x_2915_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v___x_2965_);
v___x_2970_ = v_reuseFailAlloc_3032_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
lean_object* v___x_2972_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set_tag(v___x_2939_, 1);
lean_ctor_set(v___x_2939_, 1, v___x_2966_);
lean_ctor_set(v___x_2939_, 0, v___x_2970_);
v___x_2972_ = v___x_2939_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_3031_, 1, v___x_2966_);
v___x_2972_ = v_reuseFailAlloc_3031_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
lean_object* v___x_2974_; 
if (v_isShared_2931_ == 0)
{
lean_ctor_set_tag(v___x_2930_, 1);
lean_ctor_set(v___x_2930_, 1, v___x_2972_);
lean_ctor_set(v___x_2930_, 0, v___x_2968_);
v___x_2974_ = v___x_2930_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_3030_, 1, v___x_2972_);
v___x_2974_ = v_reuseFailAlloc_3030_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2980_; 
lean_inc_n(v___x_2959_, 2);
v___x_2975_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2959_);
lean_ctor_set(v___x_2975_, 1, v___x_2961_);
lean_ctor_set(v___x_2975_, 2, v___x_2964_);
lean_ctor_set(v___x_2975_, 3, v___x_2974_);
v___x_2976_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_2977_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6));
v___x_2978_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7));
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 2);
lean_ctor_set(v___x_2925_, 1, v___x_2978_);
lean_ctor_set(v___x_2925_, 0, v___x_2959_);
v___x_2980_ = v___x_2925_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v___x_2959_);
lean_ctor_set(v_reuseFailAlloc_3029_, 1, v___x_2978_);
v___x_2980_ = v_reuseFailAlloc_3029_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2987_; 
v___x_2981_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9);
v___x_2982_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10));
lean_inc(v_currMacroScope_2958_);
lean_inc(v_quotContext_2957_);
v___x_2983_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_2982_, v_currMacroScope_2958_);
lean_inc_n(v___x_2959_, 2);
v___x_2984_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2959_);
lean_ctor_set(v___x_2984_, 1, v___x_2981_);
lean_ctor_set(v___x_2984_, 2, v___x_2983_);
lean_ctor_set(v___x_2984_, 3, v___x_2966_);
v___x_2985_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11));
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 2);
lean_ctor_set(v___x_2921_, 1, v___x_2985_);
lean_ctor_set(v___x_2921_, 0, v___x_2959_);
v___x_2987_ = v___x_2921_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v___x_2959_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v___x_2985_);
v___x_2987_ = v_reuseFailAlloc_3028_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_2988_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_2989_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
lean_inc_n(v___x_2959_, 19);
v___x_2990_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2990_, 0, v___x_2959_);
lean_ctor_set(v___x_2990_, 1, v___x_2988_);
v___x_2991_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_2992_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12);
v___x_2993_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
lean_inc_n(v_currMacroScope_2958_, 4);
lean_inc_n(v_quotContext_2957_, 4);
v___x_2994_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_2993_, v_currMacroScope_2958_);
v___x_2995_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2995_, 0, v___x_2959_);
lean_ctor_set(v___x_2995_, 1, v___x_2992_);
lean_ctor_set(v___x_2995_, 2, v___x_2994_);
lean_ctor_set(v___x_2995_, 3, v___x_2966_);
v___x_2996_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_2997_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_2998_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_2997_, v_currMacroScope_2958_);
v___x_2999_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2999_, 0, v___x_2959_);
lean_ctor_set(v___x_2999_, 1, v___x_2996_);
lean_ctor_set(v___x_2999_, 2, v___x_2998_);
lean_ctor_set(v___x_2999_, 3, v___x_2966_);
lean_inc_ref(v___x_2999_);
v___x_3000_ = l_Lean_Syntax_node2(v___x_2959_, v___x_2976_, v___x_2995_, v___x_2999_);
v___x_3001_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_3002_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3002_, 0, v___x_2959_);
lean_ctor_set(v___x_3002_, 1, v___x_2976_);
lean_ctor_set(v___x_3002_, 2, v___x_3001_);
v___x_3003_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3004_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_2959_);
lean_ctor_set(v___x_3004_, 1, v___x_3003_);
lean_inc_ref(v___x_3004_);
lean_inc_ref(v___x_3002_);
v___x_3005_ = l_Lean_Syntax_node4(v___x_2959_, v___x_2991_, v___x_3000_, v___x_3002_, v___x_3004_, v_snd_2937_);
lean_inc_ref(v___x_2990_);
v___x_3006_ = l_Lean_Syntax_node2(v___x_2959_, v___x_2989_, v___x_2990_, v___x_3005_);
v___x_3007_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14));
v___x_3008_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_2959_);
lean_ctor_set(v___x_3008_, 1, v___x_3007_);
lean_inc_ref_n(v___x_3008_, 2);
lean_inc_ref_n(v___x_2987_, 2);
lean_inc_ref_n(v___x_2980_, 2);
v___x_3009_ = l_Lean_Syntax_node5(v___x_2959_, v___x_2977_, v___x_2980_, v___x_2984_, v___x_2987_, v___x_3006_, v___x_3008_);
v___x_3010_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16);
v___x_3011_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17));
v___x_3012_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_3011_, v_currMacroScope_2958_);
v___x_3013_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3013_, 0, v___x_2959_);
lean_ctor_set(v___x_3013_, 1, v___x_3010_);
lean_ctor_set(v___x_3013_, 2, v___x_3012_);
lean_ctor_set(v___x_3013_, 3, v___x_2966_);
v___x_3014_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3015_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_2879_, v_currMacroScope_2958_);
v___x_3016_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3016_, 0, v___x_2959_);
lean_ctor_set(v___x_3016_, 1, v___x_3014_);
lean_ctor_set(v___x_3016_, 2, v___x_3015_);
lean_ctor_set(v___x_3016_, 3, v___x_2966_);
v___x_3017_ = l_Lean_Syntax_node2(v___x_2959_, v___x_2976_, v___x_3016_, v___x_2999_);
v___x_3018_ = l_Lean_Syntax_node4(v___x_2959_, v___x_2991_, v___x_3017_, v___x_3002_, v___x_3004_, v_fst_2936_);
v___x_3019_ = l_Lean_Syntax_node2(v___x_2959_, v___x_2989_, v___x_2990_, v___x_3018_);
v___x_3020_ = l_Lean_Syntax_node5(v___x_2959_, v___x_2977_, v___x_2980_, v___x_3013_, v___x_2987_, v___x_3019_, v___x_3008_);
v___x_3021_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19);
v___x_3022_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20));
v___x_3023_ = l_Lean_addMacroScope(v_quotContext_2957_, v___x_3022_, v_currMacroScope_2958_);
v___x_3024_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3024_, 0, v___x_2959_);
lean_ctor_set(v___x_3024_, 1, v___x_3021_);
lean_ctor_set(v___x_3024_, 2, v___x_3023_);
lean_ctor_set(v___x_3024_, 3, v___x_2966_);
v___x_3025_ = l_Lean_Syntax_node5(v___x_2959_, v___x_2977_, v___x_2980_, v___x_3024_, v___x_2987_, v___y_2953_, v___x_3008_);
v___x_3026_ = l_Lean_Syntax_node3(v___x_2959_, v___x_2976_, v___x_3009_, v___x_3020_, v___x_3025_);
v___x_3027_ = l_Lean_Syntax_node2(v___x_2959_, v___x_2960_, v___x_2975_, v___x_3026_);
v_a_2902_ = v___x_3027_;
goto v___jp_2901_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_2944_);
lean_del_object(v___x_2939_);
lean_dec(v_snd_2937_);
lean_dec(v_fst_2936_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2925_);
lean_del_object(v___x_2921_);
lean_del_object(v___x_2915_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2879_);
struct lean_results_1 _res = {v___y_2953_, v___y_2954_};
return _res;
}
}
else
{
uint8_t v_tag_3034_; 
lean_del_object(v___x_2944_);
lean_dec(v_default_2942_);
lean_del_object(v___x_2939_);
lean_dec(v_snd_2937_);
lean_dec(v_fst_2936_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2925_);
lean_del_object(v___x_2921_);
lean_del_object(v___x_2915_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2879_);
v_tag_3034_ = 1;
struct lean_results_1 _res = {v___y_2951_, v_tag_3034_};
return _res;
}
}
else
{
lean_dec_ref(v_points_2941_);
lean_dec(v___x_2887_);
switch(lean_obj_tag(v_default_2942_))
{
case 2:
{
lean_object* v_toCold_3035_; lean_object* v_ref_3036_; lean_object* v_quotContext_3037_; lean_object* v_currMacroScope_3038_; uint8_t v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3049_; 
v_toCold_3035_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_3035_);
v_ref_3036_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_3036_);
lean_dec_ref(v___y_2898_);
v_quotContext_3037_ = lean_ctor_get(v_toCold_3035_, 8);
lean_inc_n(v_quotContext_3037_, 2);
v_currMacroScope_3038_ = lean_ctor_get(v_toCold_3035_, 9);
lean_inc_n(v_currMacroScope_3038_, 2);
lean_dec_ref(v_toCold_3035_);
v___x_3039_ = 0;
v___x_3040_ = l_Lean_SourceInfo_fromRef(v_ref_3036_, v___x_3039_);
lean_dec(v_ref_3036_);
v___x_3041_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1));
v___x_3042_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3);
v___x_3043_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4));
lean_inc_ref(v___x_2888_);
v___x_3044_ = l_Lean_Name_mkStr2(v___x_2888_, v___x_3043_);
v___x_3045_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3044_, v_currMacroScope_3038_);
lean_inc_ref(v___x_2890_);
lean_inc_ref(v___x_2889_);
v___x_3046_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_2888_, v___x_3043_);
v___x_3047_ = lean_box(0);
lean_inc(v___x_3046_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set_tag(v___x_2944_, 1);
lean_ctor_set(v___x_2944_, 1, v___x_3047_);
lean_ctor_set(v___x_2944_, 0, v___x_3046_);
v___x_3049_ = v___x_2944_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v___x_3046_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v___x_3047_);
v___x_3049_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
lean_object* v___x_3051_; 
if (v_isShared_2916_ == 0)
{
lean_ctor_set_tag(v___x_2915_, 0);
lean_ctor_set(v___x_2915_, 0, v___x_3046_);
v___x_3051_ = v___x_2915_;
goto v_reusejp_3050_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3046_);
v___x_3051_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3050_;
}
v_reusejp_3050_:
{
lean_object* v___x_3053_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set_tag(v___x_2939_, 1);
lean_ctor_set(v___x_2939_, 1, v___x_3047_);
lean_ctor_set(v___x_2939_, 0, v___x_3051_);
v___x_3053_ = v___x_2939_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3123_, 1, v___x_3047_);
v___x_3053_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
lean_object* v___x_3055_; 
if (v_isShared_2931_ == 0)
{
lean_ctor_set_tag(v___x_2930_, 1);
lean_ctor_set(v___x_2930_, 1, v___x_3053_);
lean_ctor_set(v___x_2930_, 0, v___x_3049_);
v___x_3055_ = v___x_2930_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v___x_3053_);
v___x_3055_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3061_; 
lean_inc_n(v___x_3040_, 2);
v___x_3056_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3040_);
lean_ctor_set(v___x_3056_, 1, v___x_3042_);
lean_ctor_set(v___x_3056_, 2, v___x_3045_);
lean_ctor_set(v___x_3056_, 3, v___x_3055_);
v___x_3057_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_3058_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6));
v___x_3059_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7));
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 2);
lean_ctor_set(v___x_2925_, 1, v___x_3059_);
lean_ctor_set(v___x_2925_, 0, v___x_3040_);
v___x_3061_ = v___x_2925_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3040_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v___x_3059_);
v___x_3061_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3068_; 
v___x_3062_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9);
v___x_3063_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10));
lean_inc(v_currMacroScope_3038_);
lean_inc(v_quotContext_3037_);
v___x_3064_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3063_, v_currMacroScope_3038_);
lean_inc_n(v___x_3040_, 2);
v___x_3065_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3040_);
lean_ctor_set(v___x_3065_, 1, v___x_3062_);
lean_ctor_set(v___x_3065_, 2, v___x_3064_);
lean_ctor_set(v___x_3065_, 3, v___x_3047_);
v___x_3066_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11));
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 2);
lean_ctor_set(v___x_2921_, 1, v___x_3066_);
lean_ctor_set(v___x_2921_, 0, v___x_3040_);
v___x_3068_ = v___x_2921_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v___x_3040_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v___x_3066_);
v___x_3068_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; 
v___x_3069_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_3070_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
lean_inc_n(v___x_3040_, 22);
v___x_3071_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3040_);
lean_ctor_set(v___x_3071_, 1, v___x_3069_);
v___x_3072_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_3073_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12);
v___x_3074_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
lean_inc_n(v_currMacroScope_3038_, 5);
lean_inc_n(v_quotContext_3037_, 5);
v___x_3075_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3074_, v_currMacroScope_3038_);
v___x_3076_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3040_);
lean_ctor_set(v___x_3076_, 1, v___x_3073_);
lean_ctor_set(v___x_3076_, 2, v___x_3075_);
lean_ctor_set(v___x_3076_, 3, v___x_3047_);
v___x_3077_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_3078_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_3079_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3078_, v_currMacroScope_3038_);
v___x_3080_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3080_, 0, v___x_3040_);
lean_ctor_set(v___x_3080_, 1, v___x_3077_);
lean_ctor_set(v___x_3080_, 2, v___x_3079_);
lean_ctor_set(v___x_3080_, 3, v___x_3047_);
lean_inc_ref(v___x_3080_);
v___x_3081_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3057_, v___x_3076_, v___x_3080_);
v___x_3082_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_3083_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3040_);
lean_ctor_set(v___x_3083_, 1, v___x_3057_);
lean_ctor_set(v___x_3083_, 2, v___x_3082_);
v___x_3084_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3085_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3085_, 0, v___x_3040_);
lean_ctor_set(v___x_3085_, 1, v___x_3084_);
lean_inc_ref(v___x_3085_);
lean_inc_ref(v___x_3083_);
v___x_3086_ = l_Lean_Syntax_node4(v___x_3040_, v___x_3072_, v___x_3081_, v___x_3083_, v___x_3085_, v_snd_2937_);
lean_inc_ref(v___x_3071_);
v___x_3087_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3070_, v___x_3071_, v___x_3086_);
v___x_3088_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14));
v___x_3089_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3089_, 0, v___x_3040_);
lean_ctor_set(v___x_3089_, 1, v___x_3088_);
lean_inc_ref_n(v___x_3089_, 2);
lean_inc_ref_n(v___x_3068_, 2);
lean_inc_ref_n(v___x_3061_, 2);
v___x_3090_ = l_Lean_Syntax_node5(v___x_3040_, v___x_3058_, v___x_3061_, v___x_3065_, v___x_3068_, v___x_3087_, v___x_3089_);
v___x_3091_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16);
v___x_3092_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17));
v___x_3093_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3092_, v_currMacroScope_3038_);
v___x_3094_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3094_, 0, v___x_3040_);
lean_ctor_set(v___x_3094_, 1, v___x_3091_);
lean_ctor_set(v___x_3094_, 2, v___x_3093_);
lean_ctor_set(v___x_3094_, 3, v___x_3047_);
v___x_3095_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3096_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_2879_, v_currMacroScope_3038_);
v___x_3097_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3040_);
lean_ctor_set(v___x_3097_, 1, v___x_3095_);
lean_ctor_set(v___x_3097_, 2, v___x_3096_);
lean_ctor_set(v___x_3097_, 3, v___x_3047_);
v___x_3098_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3057_, v___x_3097_, v___x_3080_);
v___x_3099_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19);
v___x_3100_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20));
v___x_3101_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3100_, v_currMacroScope_3038_);
v___x_3102_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3102_, 0, v___x_3040_);
lean_ctor_set(v___x_3102_, 1, v___x_3099_);
lean_ctor_set(v___x_3102_, 2, v___x_3101_);
lean_ctor_set(v___x_3102_, 3, v___x_3047_);
v___x_3103_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__29);
v___x_3104_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__0));
v___x_3105_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_collectInvariantHints_spec__1___closed__7));
v___x_3106_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__30));
v___x_3107_ = l_Lean_addMacroScope(v_quotContext_3037_, v___x_3106_, v_currMacroScope_3038_);
v___x_3108_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_3104_, v___x_3105_);
v___x_3109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3109_, 0, v___x_3108_);
lean_ctor_set(v___x_3109_, 1, v___x_3047_);
v___x_3110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3110_, 0, v___x_3109_);
lean_ctor_set(v___x_3110_, 1, v___x_3047_);
v___x_3111_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3111_, 0, v___x_3040_);
lean_ctor_set(v___x_3111_, 1, v___x_3103_);
lean_ctor_set(v___x_3111_, 2, v___x_3107_);
lean_ctor_set(v___x_3111_, 3, v___x_3110_);
v___x_3112_ = l_Lean_Syntax_node5(v___x_3040_, v___x_3058_, v___x_3061_, v___x_3102_, v___x_3068_, v___x_3111_, v___x_3089_);
v___x_3113_ = l_Lean_Syntax_node1(v___x_3040_, v___x_3057_, v___x_3112_);
v___x_3114_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3041_, v_fst_2936_, v___x_3113_);
v___x_3115_ = l_Lean_Syntax_node4(v___x_3040_, v___x_3072_, v___x_3098_, v___x_3083_, v___x_3085_, v___x_3114_);
v___x_3116_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3070_, v___x_3071_, v___x_3115_);
v___x_3117_ = l_Lean_Syntax_node5(v___x_3040_, v___x_3058_, v___x_3061_, v___x_3094_, v___x_3068_, v___x_3116_, v___x_3089_);
v___x_3118_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3057_, v___x_3090_, v___x_3117_);
v___x_3119_ = l_Lean_Syntax_node2(v___x_3040_, v___x_3041_, v___x_3056_, v___x_3118_);
v_a_2902_ = v___x_3119_;
goto v___jp_2901_;
}
}
}
}
}
}
}
case 3:
{
lean_object* v_e_3126_; lean_object* v___x_3128_; uint8_t v_isShared_3129_; uint8_t v_isSharedCheck_3215_; 
lean_del_object(v___x_2915_);
v_e_3126_ = lean_ctor_get(v_default_2942_, 0);
v_isSharedCheck_3215_ = !lean_is_exclusive(v_default_2942_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3128_ = v_default_2942_;
v_isShared_3129_ = v_isSharedCheck_3215_;
goto v_resetjp_3127_;
}
else
{
lean_inc(v_e_3126_);
lean_dec(v_default_2942_);
v___x_3128_ = lean_box(0);
v_isShared_3129_ = v_isSharedCheck_3215_;
goto v_resetjp_3127_;
}
v_resetjp_3127_:
{
lean_object* v___x_3130_; lean_object* v___y_3131_; uint8_t v___y_3132_; 
v___x_3130_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_e_3126_, v___x_3130_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
if (v___y_3132_ == 0)
{
lean_object* v_toCold_3133_; lean_object* v_ref_3134_; lean_object* v_quotContext_3135_; lean_object* v_currMacroScope_3136_; uint8_t v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3147_; 
v_toCold_3133_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_3133_);
v_ref_3134_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_3134_);
lean_dec_ref(v___y_2898_);
v_quotContext_3135_ = lean_ctor_get(v_toCold_3133_, 8);
lean_inc_n(v_quotContext_3135_, 2);
v_currMacroScope_3136_ = lean_ctor_get(v_toCold_3133_, 9);
lean_inc_n(v_currMacroScope_3136_, 2);
lean_dec_ref(v_toCold_3133_);
v___x_3137_ = 0;
v___x_3138_ = l_Lean_SourceInfo_fromRef(v_ref_3134_, v___x_3137_);
lean_dec(v_ref_3134_);
v___x_3139_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1));
v___x_3140_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3);
v___x_3141_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4));
lean_inc_ref(v___x_2888_);
v___x_3142_ = l_Lean_Name_mkStr2(v___x_2888_, v___x_3141_);
v___x_3143_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3142_, v_currMacroScope_3136_);
v___x_3144_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_2888_, v___x_3141_);
v___x_3145_ = lean_box(0);
lean_inc(v___x_3144_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set_tag(v___x_2944_, 1);
lean_ctor_set(v___x_2944_, 1, v___x_3145_);
lean_ctor_set(v___x_2944_, 0, v___x_3144_);
v___x_3147_ = v___x_2944_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3214_, 1, v___x_3145_);
v___x_3147_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
lean_object* v___x_3149_; 
if (v_isShared_3129_ == 0)
{
lean_ctor_set_tag(v___x_3128_, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3144_);
v___x_3149_ = v___x_3128_;
goto v_reusejp_3148_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3144_);
v___x_3149_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3148_;
}
v_reusejp_3148_:
{
lean_object* v___x_3151_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set_tag(v___x_2939_, 1);
lean_ctor_set(v___x_2939_, 1, v___x_3145_);
lean_ctor_set(v___x_2939_, 0, v___x_3149_);
v___x_3151_ = v___x_2939_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3212_; 
v_reuseFailAlloc_3212_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3212_, 0, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3212_, 1, v___x_3145_);
v___x_3151_ = v_reuseFailAlloc_3212_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
lean_object* v___x_3153_; 
if (v_isShared_2931_ == 0)
{
lean_ctor_set_tag(v___x_2930_, 1);
lean_ctor_set(v___x_2930_, 1, v___x_3151_);
lean_ctor_set(v___x_2930_, 0, v___x_3147_);
v___x_3153_ = v___x_2930_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3211_, 1, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3159_; 
lean_inc_n(v___x_3138_, 2);
v___x_3154_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3154_, 0, v___x_3138_);
lean_ctor_set(v___x_3154_, 1, v___x_3140_);
lean_ctor_set(v___x_3154_, 2, v___x_3143_);
lean_ctor_set(v___x_3154_, 3, v___x_3153_);
v___x_3155_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_3156_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6));
v___x_3157_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7));
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 2);
lean_ctor_set(v___x_2925_, 1, v___x_3157_);
lean_ctor_set(v___x_2925_, 0, v___x_3138_);
v___x_3159_ = v___x_2925_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3210_, 1, v___x_3157_);
v___x_3159_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3166_; 
v___x_3160_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9);
v___x_3161_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10));
lean_inc(v_currMacroScope_3136_);
lean_inc(v_quotContext_3135_);
v___x_3162_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3161_, v_currMacroScope_3136_);
lean_inc_n(v___x_3138_, 2);
v___x_3163_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3138_);
lean_ctor_set(v___x_3163_, 1, v___x_3160_);
lean_ctor_set(v___x_3163_, 2, v___x_3162_);
lean_ctor_set(v___x_3163_, 3, v___x_3145_);
v___x_3164_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11));
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 2);
lean_ctor_set(v___x_2921_, 1, v___x_3164_);
lean_ctor_set(v___x_2921_, 0, v___x_3138_);
v___x_3166_ = v___x_2921_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v___x_3164_);
v___x_3166_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3167_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_3168_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
lean_inc_n(v___x_3138_, 21);
v___x_3169_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3138_);
lean_ctor_set(v___x_3169_, 1, v___x_3167_);
v___x_3170_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_3171_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12);
v___x_3172_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
lean_inc_n(v_currMacroScope_3136_, 4);
lean_inc_n(v_quotContext_3135_, 4);
v___x_3173_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3172_, v_currMacroScope_3136_);
v___x_3174_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3138_);
lean_ctor_set(v___x_3174_, 1, v___x_3171_);
lean_ctor_set(v___x_3174_, 2, v___x_3173_);
lean_ctor_set(v___x_3174_, 3, v___x_3145_);
v___x_3175_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_3176_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_3177_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3176_, v_currMacroScope_3136_);
v___x_3178_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3178_, 0, v___x_3138_);
lean_ctor_set(v___x_3178_, 1, v___x_3175_);
lean_ctor_set(v___x_3178_, 2, v___x_3177_);
lean_ctor_set(v___x_3178_, 3, v___x_3145_);
lean_inc_ref(v___x_3178_);
v___x_3179_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3155_, v___x_3174_, v___x_3178_);
v___x_3180_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_3181_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3138_);
lean_ctor_set(v___x_3181_, 1, v___x_3155_);
lean_ctor_set(v___x_3181_, 2, v___x_3180_);
v___x_3182_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3183_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3138_);
lean_ctor_set(v___x_3183_, 1, v___x_3182_);
lean_inc_ref(v___x_3183_);
lean_inc_ref(v___x_3181_);
v___x_3184_ = l_Lean_Syntax_node4(v___x_3138_, v___x_3170_, v___x_3179_, v___x_3181_, v___x_3183_, v_snd_2937_);
lean_inc_ref(v___x_3169_);
v___x_3185_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3168_, v___x_3169_, v___x_3184_);
v___x_3186_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14));
v___x_3187_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3138_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
lean_inc_ref_n(v___x_3187_, 2);
lean_inc_ref_n(v___x_3166_, 2);
lean_inc_ref_n(v___x_3159_, 2);
v___x_3188_ = l_Lean_Syntax_node5(v___x_3138_, v___x_3156_, v___x_3159_, v___x_3163_, v___x_3166_, v___x_3185_, v___x_3187_);
v___x_3189_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16);
v___x_3190_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17));
v___x_3191_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3190_, v_currMacroScope_3136_);
v___x_3192_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3138_);
lean_ctor_set(v___x_3192_, 1, v___x_3189_);
lean_ctor_set(v___x_3192_, 2, v___x_3191_);
lean_ctor_set(v___x_3192_, 3, v___x_3145_);
v___x_3193_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3194_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_2879_, v_currMacroScope_3136_);
v___x_3195_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3138_);
lean_ctor_set(v___x_3195_, 1, v___x_3193_);
lean_ctor_set(v___x_3195_, 2, v___x_3194_);
lean_ctor_set(v___x_3195_, 3, v___x_3145_);
v___x_3196_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3155_, v___x_3195_, v___x_3178_);
v___x_3197_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__19);
v___x_3198_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__20));
v___x_3199_ = l_Lean_addMacroScope(v_quotContext_3135_, v___x_3198_, v_currMacroScope_3136_);
v___x_3200_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3200_, 0, v___x_3138_);
lean_ctor_set(v___x_3200_, 1, v___x_3197_);
lean_ctor_set(v___x_3200_, 2, v___x_3199_);
lean_ctor_set(v___x_3200_, 3, v___x_3145_);
v___x_3201_ = l_Lean_Syntax_node5(v___x_3138_, v___x_3156_, v___x_3159_, v___x_3200_, v___x_3166_, v___y_3131_, v___x_3187_);
v___x_3202_ = l_Lean_Syntax_node1(v___x_3138_, v___x_3155_, v___x_3201_);
v___x_3203_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3139_, v_fst_2936_, v___x_3202_);
v___x_3204_ = l_Lean_Syntax_node4(v___x_3138_, v___x_3170_, v___x_3196_, v___x_3181_, v___x_3183_, v___x_3203_);
v___x_3205_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3168_, v___x_3169_, v___x_3204_);
v___x_3206_ = l_Lean_Syntax_node5(v___x_3138_, v___x_3156_, v___x_3159_, v___x_3192_, v___x_3166_, v___x_3205_, v___x_3187_);
v___x_3207_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3155_, v___x_3188_, v___x_3206_);
v___x_3208_ = l_Lean_Syntax_node2(v___x_3138_, v___x_3139_, v___x_3154_, v___x_3207_);
v_a_2902_ = v___x_3208_;
goto v___jp_2901_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_3128_);
lean_del_object(v___x_2944_);
lean_del_object(v___x_2939_);
lean_dec(v_snd_2937_);
lean_dec(v_fst_2936_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2925_);
lean_del_object(v___x_2921_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2879_);
struct lean_results_1 _res = {v___y_3131_, v___y_3132_};
return _res;
}
}
}
default: 
{
lean_object* v_toCold_3216_; lean_object* v_ref_3217_; lean_object* v_quotContext_3218_; lean_object* v_currMacroScope_3219_; uint8_t v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3230_; 
lean_dec(v_default_2942_);
v_toCold_3216_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_3216_);
v_ref_3217_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_3217_);
lean_dec_ref(v___y_2898_);
v_quotContext_3218_ = lean_ctor_get(v_toCold_3216_, 8);
lean_inc_n(v_quotContext_3218_, 2);
v_currMacroScope_3219_ = lean_ctor_get(v_toCold_3216_, 9);
lean_inc_n(v_currMacroScope_3219_, 2);
lean_dec_ref(v_toCold_3216_);
v___x_3220_ = 0;
v___x_3221_ = l_Lean_SourceInfo_fromRef(v_ref_3217_, v___x_3220_);
lean_dec(v_ref_3217_);
v___x_3222_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1));
v___x_3223_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3);
v___x_3224_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4));
lean_inc_ref(v___x_2888_);
v___x_3225_ = l_Lean_Name_mkStr2(v___x_2888_, v___x_3224_);
v___x_3226_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_3225_, v_currMacroScope_3219_);
v___x_3227_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_2888_, v___x_3224_);
v___x_3228_ = lean_box(0);
lean_inc(v___x_3227_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set_tag(v___x_2944_, 1);
lean_ctor_set(v___x_2944_, 1, v___x_3228_);
lean_ctor_set(v___x_2944_, 0, v___x_3227_);
v___x_3230_ = v___x_2944_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v___x_3227_);
lean_ctor_set(v_reuseFailAlloc_3290_, 1, v___x_3228_);
v___x_3230_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
lean_object* v___x_3232_; 
if (v_isShared_2916_ == 0)
{
lean_ctor_set_tag(v___x_2915_, 0);
lean_ctor_set(v___x_2915_, 0, v___x_3227_);
v___x_3232_ = v___x_2915_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v___x_3227_);
v___x_3232_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
lean_object* v___x_3234_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set_tag(v___x_2939_, 1);
lean_ctor_set(v___x_2939_, 1, v___x_3228_);
lean_ctor_set(v___x_2939_, 0, v___x_3232_);
v___x_3234_ = v___x_2939_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3288_; 
v_reuseFailAlloc_3288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3288_, 0, v___x_3232_);
lean_ctor_set(v_reuseFailAlloc_3288_, 1, v___x_3228_);
v___x_3234_ = v_reuseFailAlloc_3288_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
lean_object* v___x_3236_; 
if (v_isShared_2931_ == 0)
{
lean_ctor_set_tag(v___x_2930_, 1);
lean_ctor_set(v___x_2930_, 1, v___x_3234_);
lean_ctor_set(v___x_2930_, 0, v___x_3230_);
v___x_3236_ = v___x_2930_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3230_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v___x_3234_);
v___x_3236_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3242_; 
lean_inc_n(v___x_3221_, 2);
v___x_3237_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3221_);
lean_ctor_set(v___x_3237_, 1, v___x_3223_);
lean_ctor_set(v___x_3237_, 2, v___x_3226_);
lean_ctor_set(v___x_3237_, 3, v___x_3236_);
v___x_3238_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_3239_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6));
v___x_3240_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7));
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 2);
lean_ctor_set(v___x_2925_, 1, v___x_3240_);
lean_ctor_set(v___x_2925_, 0, v___x_3221_);
v___x_3242_ = v___x_2925_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v___x_3221_);
lean_ctor_set(v_reuseFailAlloc_3286_, 1, v___x_3240_);
v___x_3242_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3249_; 
v___x_3243_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9);
v___x_3244_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10));
lean_inc(v_currMacroScope_3219_);
lean_inc(v_quotContext_3218_);
v___x_3245_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_3244_, v_currMacroScope_3219_);
lean_inc_n(v___x_3221_, 2);
v___x_3246_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3246_, 0, v___x_3221_);
lean_ctor_set(v___x_3246_, 1, v___x_3243_);
lean_ctor_set(v___x_3246_, 2, v___x_3245_);
lean_ctor_set(v___x_3246_, 3, v___x_3228_);
v___x_3247_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11));
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 2);
lean_ctor_set(v___x_2921_, 1, v___x_3247_);
lean_ctor_set(v___x_2921_, 0, v___x_3221_);
v___x_3249_ = v___x_2921_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v___x_3221_);
lean_ctor_set(v_reuseFailAlloc_3285_, 1, v___x_3247_);
v___x_3249_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; 
v___x_3250_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_3251_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
lean_inc_n(v___x_3221_, 17);
v___x_3252_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3221_);
lean_ctor_set(v___x_3252_, 1, v___x_3250_);
v___x_3253_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_3254_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12);
v___x_3255_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
lean_inc_n(v_currMacroScope_3219_, 3);
lean_inc_n(v_quotContext_3218_, 3);
v___x_3256_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_3255_, v_currMacroScope_3219_);
v___x_3257_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3221_);
lean_ctor_set(v___x_3257_, 1, v___x_3254_);
lean_ctor_set(v___x_3257_, 2, v___x_3256_);
lean_ctor_set(v___x_3257_, 3, v___x_3228_);
v___x_3258_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_3259_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_3260_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_3259_, v_currMacroScope_3219_);
v___x_3261_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3221_);
lean_ctor_set(v___x_3261_, 1, v___x_3258_);
lean_ctor_set(v___x_3261_, 2, v___x_3260_);
lean_ctor_set(v___x_3261_, 3, v___x_3228_);
lean_inc_ref(v___x_3261_);
v___x_3262_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3238_, v___x_3257_, v___x_3261_);
v___x_3263_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_3264_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3264_, 0, v___x_3221_);
lean_ctor_set(v___x_3264_, 1, v___x_3238_);
lean_ctor_set(v___x_3264_, 2, v___x_3263_);
v___x_3265_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3266_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3221_);
lean_ctor_set(v___x_3266_, 1, v___x_3265_);
lean_inc_ref(v___x_3266_);
lean_inc_ref(v___x_3264_);
v___x_3267_ = l_Lean_Syntax_node4(v___x_3221_, v___x_3253_, v___x_3262_, v___x_3264_, v___x_3266_, v_snd_2937_);
lean_inc_ref(v___x_3252_);
v___x_3268_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3251_, v___x_3252_, v___x_3267_);
v___x_3269_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14));
v___x_3270_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3270_, 0, v___x_3221_);
lean_ctor_set(v___x_3270_, 1, v___x_3269_);
lean_inc_ref(v___x_3270_);
lean_inc_ref(v___x_3249_);
lean_inc_ref(v___x_3242_);
v___x_3271_ = l_Lean_Syntax_node5(v___x_3221_, v___x_3239_, v___x_3242_, v___x_3246_, v___x_3249_, v___x_3268_, v___x_3270_);
v___x_3272_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16);
v___x_3273_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17));
v___x_3274_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_3273_, v_currMacroScope_3219_);
v___x_3275_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3221_);
lean_ctor_set(v___x_3275_, 1, v___x_3272_);
lean_ctor_set(v___x_3275_, 2, v___x_3274_);
lean_ctor_set(v___x_3275_, 3, v___x_3228_);
v___x_3276_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3277_ = l_Lean_addMacroScope(v_quotContext_3218_, v___x_2879_, v_currMacroScope_3219_);
v___x_3278_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3278_, 0, v___x_3221_);
lean_ctor_set(v___x_3278_, 1, v___x_3276_);
lean_ctor_set(v___x_3278_, 2, v___x_3277_);
lean_ctor_set(v___x_3278_, 3, v___x_3228_);
v___x_3279_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3238_, v___x_3278_, v___x_3261_);
v___x_3280_ = l_Lean_Syntax_node4(v___x_3221_, v___x_3253_, v___x_3279_, v___x_3264_, v___x_3266_, v_fst_2936_);
v___x_3281_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3251_, v___x_3252_, v___x_3280_);
v___x_3282_ = l_Lean_Syntax_node5(v___x_3221_, v___x_3239_, v___x_3242_, v___x_3275_, v___x_3249_, v___x_3281_, v___x_3270_);
v___x_3283_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3238_, v___x_3271_, v___x_3282_);
v___x_3284_ = l_Lean_Syntax_node2(v___x_3221_, v___x_3222_, v___x_3237_, v___x_3283_);
v_a_2902_ = v___x_3284_;
goto v___jp_2901_;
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
uint8_t v_tag_3293_; 
lean_del_object(v___x_2930_);
lean_dec(v_snd_2928_);
lean_del_object(v___x_2925_);
lean_del_object(v___x_2921_);
lean_del_object(v___x_2915_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2887_);
lean_dec(v___x_2879_);
v_tag_3293_ = 1;
struct lean_results_1 _res = {v___y_2934_, v_tag_3293_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3373_; 
lean_dec(v___y_2905_);
lean_dec(v___x_2887_);
lean_dec(v___x_2885_);
lean_dec_ref(v___x_2880_);
v_isSharedCheck_3373_ = !lean_is_exclusive(v_val_2909_);
if (v_isSharedCheck_3373_ == 0)
{
lean_object* v_unused_3374_; lean_object* v_unused_3375_; 
v_unused_3374_ = lean_ctor_get(v_val_2909_, 1);
lean_dec(v_unused_3374_);
v_unused_3375_ = lean_ctor_get(v_val_2909_, 0);
lean_dec(v_unused_3375_);
v___x_3300_ = v_val_2909_;
v_isShared_3301_ = v_isSharedCheck_3373_;
goto v_resetjp_3299_;
}
else
{
lean_dec(v_val_2909_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3373_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v_toCold_3302_; lean_object* v_ref_3303_; lean_object* v_quotContext_3304_; lean_object* v_currMacroScope_3305_; uint8_t v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3316_; 
v_toCold_3302_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_3302_);
v_ref_3303_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_3303_);
lean_dec_ref(v___y_2898_);
v_quotContext_3304_ = lean_ctor_get(v_toCold_3302_, 8);
lean_inc_n(v_quotContext_3304_, 2);
v_currMacroScope_3305_ = lean_ctor_get(v_toCold_3302_, 9);
lean_inc_n(v_currMacroScope_3305_, 2);
lean_dec_ref(v_toCold_3302_);
v___x_3306_ = 0;
v___x_3307_ = l_Lean_SourceInfo_fromRef(v_ref_3303_, v___x_3306_);
lean_dec(v_ref_3303_);
v___x_3308_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__1));
v___x_3309_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__3);
v___x_3310_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__4));
lean_inc_ref(v___x_2888_);
v___x_3311_ = l_Lean_Name_mkStr2(v___x_2888_, v___x_3310_);
v___x_3312_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_3311_, v_currMacroScope_3305_);
v___x_3313_ = l_Lean_Name_mkStr4(v___x_2889_, v___x_2890_, v___x_2888_, v___x_3310_);
v___x_3314_ = lean_box(0);
lean_inc(v___x_3313_);
if (v_isShared_3301_ == 0)
{
lean_ctor_set_tag(v___x_3300_, 1);
lean_ctor_set(v___x_3300_, 1, v___x_3314_);
lean_ctor_set(v___x_3300_, 0, v___x_3313_);
v___x_3316_ = v___x_3300_;
goto v_reusejp_3315_;
}
else
{
lean_object* v_reuseFailAlloc_3372_; 
v_reuseFailAlloc_3372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3372_, 0, v___x_3313_);
lean_ctor_set(v_reuseFailAlloc_3372_, 1, v___x_3314_);
v___x_3316_ = v_reuseFailAlloc_3372_;
goto v_reusejp_3315_;
}
v_reusejp_3315_:
{
lean_object* v___x_3318_; 
if (v_isShared_2912_ == 0)
{
lean_ctor_set_tag(v___x_2911_, 0);
lean_ctor_set(v___x_2911_, 0, v___x_3313_);
v___x_3318_ = v___x_2911_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3371_; 
v_reuseFailAlloc_3371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3371_, 0, v___x_3313_);
v___x_3318_ = v_reuseFailAlloc_3371_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
lean_ctor_set(v___x_3319_, 1, v___x_3314_);
v___x_3320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3316_);
lean_ctor_set(v___x_3320_, 1, v___x_3319_);
lean_inc_n(v___x_3307_, 23);
v___x_3321_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3307_);
lean_ctor_set(v___x_3321_, 1, v___x_3309_);
lean_ctor_set(v___x_3321_, 2, v___x_3312_);
lean_ctor_set(v___x_3321_, 3, v___x_3320_);
v___x_3322_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_3323_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__6));
v___x_3324_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__7));
v___x_3325_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3325_, 0, v___x_3307_);
lean_ctor_set(v___x_3325_, 1, v___x_3324_);
v___x_3326_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__9);
v___x_3327_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__10));
lean_inc_n(v_currMacroScope_3305_, 4);
lean_inc_n(v_quotContext_3304_, 4);
v___x_3328_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_3327_, v_currMacroScope_3305_);
v___x_3329_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3307_);
lean_ctor_set(v___x_3329_, 1, v___x_3326_);
lean_ctor_set(v___x_3329_, 2, v___x_3328_);
lean_ctor_set(v___x_3329_, 3, v___x_3314_);
v___x_3330_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__11));
v___x_3331_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3331_, 0, v___x_3307_);
lean_ctor_set(v___x_3331_, 1, v___x_3330_);
v___x_3332_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__0));
v___x_3333_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__1));
v___x_3334_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3334_, 0, v___x_3307_);
lean_ctor_set(v___x_3334_, 1, v___x_3332_);
v___x_3335_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__3));
v___x_3336_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__12);
v___x_3337_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__4___closed__1));
v___x_3338_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_3337_, v_currMacroScope_3305_);
v___x_3339_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3339_, 0, v___x_3307_);
lean_ctor_set(v___x_3339_, 1, v___x_3336_);
lean_ctor_set(v___x_3339_, 2, v___x_3338_);
lean_ctor_set(v___x_3339_, 3, v___x_3314_);
v___x_3340_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_3341_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_3342_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_3341_, v_currMacroScope_3305_);
v___x_3343_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3343_, 0, v___x_3307_);
lean_ctor_set(v___x_3343_, 1, v___x_3340_);
lean_ctor_set(v___x_3343_, 2, v___x_3342_);
lean_ctor_set(v___x_3343_, 3, v___x_3314_);
lean_inc_ref(v___x_3343_);
v___x_3344_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3322_, v___x_3339_, v___x_3343_);
v___x_3345_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
v___x_3346_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3346_, 0, v___x_3307_);
lean_ctor_set(v___x_3346_, 1, v___x_3322_);
lean_ctor_set(v___x_3346_, 2, v___x_3345_);
v___x_3347_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3348_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3307_);
lean_ctor_set(v___x_3348_, 1, v___x_3347_);
v___x_3349_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22));
v___x_3350_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__23));
v___x_3351_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3351_, 0, v___x_3307_);
lean_ctor_set(v___x_3351_, 1, v___x_3350_);
v___x_3352_ = l_Lean_Syntax_node1(v___x_3307_, v___x_3349_, v___x_3351_);
lean_inc(v___x_3352_);
lean_inc_ref(v___x_3348_);
lean_inc_ref(v___x_3346_);
v___x_3353_ = l_Lean_Syntax_node4(v___x_3307_, v___x_3335_, v___x_3344_, v___x_3346_, v___x_3348_, v___x_3352_);
lean_inc_ref(v___x_3334_);
v___x_3354_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3333_, v___x_3334_, v___x_3353_);
v___x_3355_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__14));
v___x_3356_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3356_, 0, v___x_3307_);
lean_ctor_set(v___x_3356_, 1, v___x_3355_);
lean_inc_ref(v___x_3356_);
lean_inc_ref(v___x_3331_);
lean_inc_ref(v___x_3325_);
v___x_3357_ = l_Lean_Syntax_node5(v___x_3307_, v___x_3323_, v___x_3325_, v___x_3329_, v___x_3331_, v___x_3354_, v___x_3356_);
v___x_3358_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__16);
v___x_3359_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__17));
v___x_3360_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_3359_, v_currMacroScope_3305_);
v___x_3361_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3361_, 0, v___x_3307_);
lean_ctor_set(v___x_3361_, 1, v___x_3358_);
lean_ctor_set(v___x_3361_, 2, v___x_3360_);
lean_ctor_set(v___x_3361_, 3, v___x_3314_);
v___x_3362_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3363_ = l_Lean_addMacroScope(v_quotContext_3304_, v___x_2879_, v_currMacroScope_3305_);
v___x_3364_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3307_);
lean_ctor_set(v___x_3364_, 1, v___x_3362_);
lean_ctor_set(v___x_3364_, 2, v___x_3363_);
lean_ctor_set(v___x_3364_, 3, v___x_3314_);
v___x_3365_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3322_, v___x_3364_, v___x_3343_);
v___x_3366_ = l_Lean_Syntax_node4(v___x_3307_, v___x_3335_, v___x_3365_, v___x_3346_, v___x_3348_, v___x_3352_);
v___x_3367_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3333_, v___x_3334_, v___x_3366_);
v___x_3368_ = l_Lean_Syntax_node5(v___x_3307_, v___x_3323_, v___x_3325_, v___x_3361_, v___x_3331_, v___x_3367_, v___x_3356_);
v___x_3369_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3322_, v___x_3357_, v___x_3368_);
v___x_3370_ = l_Lean_Syntax_node2(v___x_3307_, v___x_3308_, v___x_3321_, v___x_3369_);
v_a_2902_ = v___x_3370_;
goto v___jp_2901_;
}
}
}
}
}
}
else
{
lean_dec(v___y_2907_);
lean_dec_ref(v___x_2888_);
if (lean_obj_tag(v___y_2905_) == 1)
{
lean_object* v_val_3377_; lean_object* v_snd_3378_; lean_object* v_fst_3379_; lean_object* v_snd_3380_; lean_object* v___f_3381_; lean_object* v___y_3382_; uint8_t v___y_3383_; 
v_val_3377_ = lean_ctor_get(v___y_2905_, 0);
lean_inc(v_val_3377_);
lean_dec_ref_known(v___y_2905_, 1);
v_snd_3378_ = lean_ctor_get(v_val_3377_, 1);
lean_inc(v_snd_3378_);
v_fst_3379_ = lean_ctor_get(v_val_3377_, 0);
lean_inc(v_fst_3379_);
lean_dec(v_val_3377_);
v_snd_3380_ = lean_ctor_get(v_snd_3378_, 1);
lean_inc(v_snd_3380_);
lean_dec(v_snd_3378_);
lean_inc(v___x_2879_);
v___f_3381_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__6___boxed), 19, 9);
lean_closure_set(v___f_3381_, 0, v_fst_3379_);
lean_closure_set(v___f_3381_, 1, v_snd_3380_);
lean_closure_set(v___f_3381_, 2, v___x_2891_);
lean_closure_set(v___f_3381_, 3, v___x_2879_);
lean_closure_set(v___f_3381_, 4, v___x_2885_);
lean_closure_set(v___f_3381_, 5, v___x_2887_);
lean_closure_set(v___f_3381_, 6, v___x_2889_);
lean_closure_set(v___f_3381_, 7, v___x_2890_);
lean_closure_set(v___f_3381_, 8, v_arg_2884_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v___x_2879_, v___x_2880_, v___f_3381_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_3382_ = _res.v0;
v___y_3383_ = _res.v1;
}
lean_dec_ref(v___y_2898_);
if (v___y_3383_ == 0)
{
v_a_2902_ = v___y_3382_;
goto v___jp_2901_;
}
else
{
struct lean_results_1 _res = {v___y_3382_, v___y_3383_};
return _res;
}
}
else
{
lean_object* v_toCold_3384_; lean_object* v_ref_3385_; lean_object* v_quotContext_3386_; lean_object* v_currMacroScope_3387_; uint8_t v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
lean_dec(v___y_2905_);
lean_dec(v___x_2887_);
lean_dec(v___x_2885_);
lean_dec_ref(v_arg_2884_);
lean_dec_ref(v___x_2880_);
v_toCold_3384_ = lean_ctor_get(v___y_2898_, 0);
lean_inc_ref(v_toCold_3384_);
v_ref_3385_ = lean_ctor_get(v___y_2898_, 2);
lean_inc(v_ref_3385_);
lean_dec_ref(v___y_2898_);
v_quotContext_3386_ = lean_ctor_get(v_toCold_3384_, 8);
lean_inc_n(v_quotContext_3386_, 2);
v_currMacroScope_3387_ = lean_ctor_get(v_toCold_3384_, 9);
lean_inc_n(v_currMacroScope_3387_, 2);
lean_dec_ref(v_toCold_3384_);
v___x_3388_ = 0;
v___x_3389_ = l_Lean_SourceInfo_fromRef(v_ref_3385_, v___x_3388_);
lean_dec(v_ref_3385_);
v___x_3390_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__9));
v___x_3391_ = l_Lean_Name_mkStr3(v___x_2889_, v___x_2890_, v___x_3390_);
v___x_3392_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__7));
v___x_3393_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6, &l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6_once, _init_l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__6);
lean_inc_n(v___x_3389_, 13);
v___x_3394_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3389_);
lean_ctor_set(v___x_3394_, 1, v___x_3392_);
lean_ctor_set(v___x_3394_, 2, v___x_3393_);
v___x_3395_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__10));
v___x_3396_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___x_3389_);
lean_ctor_set(v___x_3396_, 1, v___x_3395_);
v___x_3397_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__5));
v___x_3398_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__21));
v___x_3399_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__22));
v___x_3400_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3400_, 0, v___x_3389_);
lean_ctor_set(v___x_3400_, 1, v___x_3399_);
v___x_3401_ = l_String_toRawSubstring_x27(v___x_2891_);
v___x_3402_ = l_Lean_addMacroScope(v_quotContext_3386_, v___x_2879_, v_currMacroScope_3387_);
v___x_3403_ = lean_box(0);
v___x_3404_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3389_);
lean_ctor_set(v___x_3404_, 1, v___x_3401_);
lean_ctor_set(v___x_3404_, 2, v___x_3402_);
lean_ctor_set(v___x_3404_, 3, v___x_3403_);
v___x_3405_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__0));
v___x_3406_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3389_);
lean_ctor_set(v___x_3406_, 1, v___x_3405_);
v___x_3407_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13, &l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__13);
v___x_3408_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___closed__1));
v___x_3409_ = l_Lean_addMacroScope(v_quotContext_3386_, v___x_3408_, v_currMacroScope_3387_);
v___x_3410_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3389_);
lean_ctor_set(v___x_3410_, 1, v___x_3407_);
lean_ctor_set(v___x_3410_, 2, v___x_3409_);
lean_ctor_set(v___x_3410_, 3, v___x_3403_);
v___x_3411_ = l_Lean_Syntax_node3(v___x_3389_, v___x_3397_, v___x_3404_, v___x_3406_, v___x_3410_);
v___x_3412_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_suggestInvariant_postCondWithMultipleConditions___closed__7));
v___x_3413_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3389_);
lean_ctor_set(v___x_3413_, 1, v___x_3412_);
v___x_3414_ = l_Lean_Syntax_node3(v___x_3389_, v___x_3398_, v___x_3400_, v___x_3411_, v___x_3413_);
v___x_3415_ = l_Lean_Syntax_node1(v___x_3389_, v___x_3397_, v___x_3414_);
v___x_3416_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__5___closed__4));
v___x_3417_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3389_);
lean_ctor_set(v___x_3417_, 1, v___x_3416_);
v___x_3418_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__22));
v___x_3419_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___closed__23));
v___x_3420_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3389_);
lean_ctor_set(v___x_3420_, 1, v___x_3419_);
v___x_3421_ = l_Lean_Syntax_node1(v___x_3389_, v___x_3418_, v___x_3420_);
v___x_3422_ = l_Lean_Syntax_node5(v___x_3389_, v___x_3391_, v___x_3394_, v___x_3396_, v___x_3415_, v___x_3417_, v___x_3421_);
v_a_2902_ = v___x_3422_;
goto v___jp_2901_;
}
}
}
else
{
uint8_t v_tag_3423_; 
lean_dec(v___y_2905_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2887_);
lean_dec(v___x_2885_);
lean_dec_ref(v_arg_2884_);
lean_dec_ref(v___x_2880_);
lean_dec(v___x_2879_);
v_tag_3423_ = 1;
struct lean_results_1 _res = {v___y_2907_, v_tag_3423_};
return _res;
}
}
else
{
uint8_t v_tag_3424_; 
lean_dec_ref(v___y_2898_);
lean_dec_ref(v___x_2891_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v___x_2889_);
lean_dec_ref(v___x_2888_);
lean_dec(v___x_2887_);
lean_dec(v___x_2885_);
lean_dec_ref(v_arg_2884_);
lean_dec(v_inv_2883_);
lean_dec_ref(v___x_2880_);
lean_dec(v___x_2879_);
v_tag_3424_ = 1;
struct lean_results_1 _res = {v___y_2905_, v_tag_3424_};
return _res;
}
v___jp_2901_:
{
lean_object* v___x_2903_; uint8_t v_tag_2904_; 
v___x_2903_ = l_Lean_Syntax_eraseQuoteMacroScopes(v_a_2902_);
v_tag_2904_ = 0;
struct lean_results_1 _res = {v___x_2903_, v_tag_2904_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___boxed(lean_object** _args){
lean_object* v___x_3425_ = _args[0];
lean_object* v___x_3426_ = _args[1];
lean_object* v___f_3427_ = _args[2];
lean_object* v_a_3428_ = _args[3];
lean_object* v_inv_3429_ = _args[4];
lean_object* v_arg_3430_ = _args[5];
lean_object* v___x_3431_ = _args[6];
lean_object* v___x_3432_ = _args[7];
lean_object* v___x_3433_ = _args[8];
lean_object* v___x_3434_ = _args[9];
lean_object* v___x_3435_ = _args[10];
lean_object* v___x_3436_ = _args[11];
lean_object* v___x_3437_ = _args[12];
lean_object* v___y_3438_ = _args[13];
lean_object* v___y_3439_ = _args[14];
lean_object* v___y_3440_ = _args[15];
lean_object* v___y_3441_ = _args[16];
lean_object* v___y_3442_ = _args[17];
lean_object* v___y_3443_ = _args[18];
lean_object* v___y_3444_ = _args[19];
lean_object* v___y_3445_ = _args[20];
lean_object* v___y_3446_ = _args[21];
_start:
{
uint8_t v___x_72450__boxed_3447_; lean_object* v_res_3448_; 
v___x_72450__boxed_3447_ = lean_unbox(v___x_3432_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7(v___x_3425_, v___x_3426_, v___f_3427_, v_a_3428_, v_inv_3429_, v_arg_3430_, v___x_3431_, v___x_72450__boxed_3447_, v___x_3433_, v___x_3434_, v___x_3435_, v___x_3436_, v___x_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_);
v_res_3448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3448_, 0, _res.v0);
}
lean_dec(v___y_3445_);
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec(v___y_3441_);
lean_dec_ref(v___y_3440_);
lean_dec(v___y_3439_);
lean_dec_ref(v___y_3438_);
lean_dec_ref(v_a_3428_);
return v_res_3448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1(lean_object* v_msgData_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v___x_3455_; lean_object* v_env_3456_; uint8_t v___x_3457_; lean_object* v_env_3458_; lean_object* v___x_3459_; lean_object* v_toCold_3460_; lean_object* v_mctx_3461_; lean_object* v_lctx_3462_; lean_object* v_options_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; uint8_t v_tag_3466_; 
v___x_3455_ = lean_st_ref_get(v___y_3453_);
v_env_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc_ref(v_env_3456_);
lean_dec(v___x_3455_);
v___x_3457_ = 0;
v_env_3458_ = l_Lean_Environment_setRecordingDeps(v_env_3456_, v___x_3457_);
v___x_3459_ = lean_st_ref_get(v___y_3451_);
v_toCold_3460_ = lean_ctor_get(v___y_3452_, 0);
v_mctx_3461_ = lean_ctor_get(v___x_3459_, 0);
lean_inc_ref(v_mctx_3461_);
lean_dec(v___x_3459_);
v_lctx_3462_ = lean_ctor_get(v___y_3450_, 2);
v_options_3463_ = lean_ctor_get(v_toCold_3460_, 2);
lean_inc_ref(v_options_3463_);
lean_inc_ref(v_lctx_3462_);
v___x_3464_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3464_, 0, v_env_3458_);
lean_ctor_set(v___x_3464_, 1, v_mctx_3461_);
lean_ctor_set(v___x_3464_, 2, v_lctx_3462_);
lean_ctor_set(v___x_3464_, 3, v_options_3463_);
v___x_3465_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3465_, 0, v___x_3464_);
lean_ctor_set(v___x_3465_, 1, v_msgData_3449_);
v_tag_3466_ = 0;
struct lean_results_1 _res = {v___x_3465_, v_tag_3466_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1___boxed(lean_object* v_msgData_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_){
_start:
{
lean_object* v_res_3473_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1(v_msgData_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
v_res_3473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3473_, 0, _res.v0);
}
lean_dec(v___y_3471_);
lean_dec_ref(v___y_3470_);
lean_dec(v___y_3469_);
lean_dec_ref(v___y_3468_);
return v_res_3473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg(lean_object* v_msg_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v_ref_3480_; lean_object* v___y_3481_; uint8_t v___y_3482_; lean_object* v___x_3483_; uint8_t v_tag_3484_; 
v_ref_3480_ = lean_ctor_get(v___y_3477_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1_spec__1(v_msg_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
v___y_3481_ = _res.v0;
v___y_3482_ = _res.v1;
}
lean_inc(v_ref_3480_);
v___x_3483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3483_, 0, v_ref_3480_);
lean_ctor_set(v___x_3483_, 1, v___y_3481_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___x_3483_, v_tag_3484_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg___boxed(lean_object* v_msg_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_){
_start:
{
lean_object* v_res_3491_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg(v_msg_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_);
v_res_3491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3491_, 0, _res.v0);
}
lean_dec(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
return v_res_3491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6(lean_object* v_as_3498_, size_t v_i_3499_, size_t v_stop_3500_, lean_object* v_b_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_){
_start:
{
lean_object* v_a_3512_; lean_object* v___y_3518_; lean_object* v_a_3521_; uint8_t v___x_3523_; 
v___x_3523_ = lean_usize_dec_eq(v_i_3499_, v_stop_3500_);
if (v___x_3523_ == 0)
{
lean_object* v___x_3524_; lean_object* v___y_3525_; uint8_t v___y_3526_; 
v___x_3524_ = lean_array_uget_borrowed(v_as_3498_, v_i_3499_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_3503_, v___y_3505_, v___y_3507_, v___y_3509_);
v___y_3525_ = _res.v0;
v___y_3526_ = _res.v1;
}
if (v___y_3526_ == 0)
{
lean_object* v___y_3528_; lean_object* v_a_3529_; lean_object* v_ref_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___y_3544_; uint8_t v___y_3545_; 
v_ref_3538_ = lean_ctor_get(v___y_3508_, 2);
v___x_3539_ = l_Lean_SourceInfo_fromRef(v_ref_3538_, v___x_3523_);
v___x_3540_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__0));
v___x_3541_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___closed__1));
lean_inc(v___x_3539_);
v___x_3542_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3542_, 0, v___x_3539_);
lean_ctor_set(v___x_3542_, 1, v___x_3540_);
v___x_3543_ = l_Lean_Syntax_node1(v___x_3539_, v___x_3541_, v___x_3542_);
lean_inc(v___x_3524_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_duplicateMVar(v___x_3524_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
v___y_3544_ = _res.v0;
v___y_3545_ = _res.v1;
}
if (v___y_3545_ == 0)
{
lean_object* v___y_3546_; uint8_t v___y_3547_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTacticAt(v___x_3543_, v___y_3544_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
v___y_3546_ = _res.v0;
v___y_3547_ = _res.v1;
}
if (v___y_3547_ == 0)
{
lean_object* v___x_3548_; 
lean_dec(v___y_3525_);
v___x_3548_ = lean_array_mk(v___y_3546_);
v_a_3521_ = v___x_3548_;
goto v___jp_3520_;
}
else
{
lean_object* v___x_3549_; 
lean_inc(v___y_3546_);
v___x_3549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3549_, 0, v___y_3546_);
v___y_3528_ = v___x_3549_;
v_a_3529_ = v___y_3546_;
goto v___jp_3527_;
}
}
else
{
lean_object* v___x_3550_; 
lean_dec(v___x_3543_);
lean_inc(v___y_3544_);
v___x_3550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3550_, 0, v___y_3544_);
v___y_3528_ = v___x_3550_;
v_a_3529_ = v___y_3544_;
goto v___jp_3527_;
}
v___jp_3527_:
{
uint8_t v___x_3530_; 
v___x_3530_ = l_Lean_Exception_isInterrupt(v_a_3529_);
if (v___x_3530_ == 0)
{
uint8_t v___x_3531_; 
v___x_3531_ = l_Lean_Exception_isRuntime(v_a_3529_);
if (v___x_3531_ == 0)
{
lean_object* v___y_3532_; uint8_t v___y_3533_; 
lean_dec_ref(v___y_3528_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_3525_, v___x_3531_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
v___y_3532_ = _res.v0;
v___y_3533_ = _res.v1;
}
if (v___y_3533_ == 0)
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
lean_dec(v___y_3532_);
v___x_3534_ = lean_unsigned_to_nat(1u);
v___x_3535_ = lean_mk_empty_array_with_capacity(v___x_3534_);
lean_inc(v___x_3524_);
v___x_3536_ = lean_array_push(v___x_3535_, v___x_3524_);
v_a_3521_ = v___x_3536_;
goto v___jp_3520_;
}
else
{
uint8_t v_tag_3537_; 
lean_dec_ref(v_b_3501_);
v_tag_3537_ = 1;
struct lean_results_1 _res = {v___y_3532_, v_tag_3537_};
return _res;
}
}
else
{
lean_dec(v___y_3525_);
lean_dec_ref(v_b_3501_);
v___y_3518_ = v___y_3528_;
goto v___jp_3517_;
}
}
else
{
lean_dec_ref(v_a_3529_);
lean_dec(v___y_3525_);
lean_dec_ref(v_b_3501_);
v___y_3518_ = v___y_3528_;
goto v___jp_3517_;
}
}
}
else
{
uint8_t v_tag_3551_; 
lean_dec_ref(v_b_3501_);
v_tag_3551_ = 1;
struct lean_results_1 _res = {v___y_3525_, v_tag_3551_};
return _res;
}
}
else
{
uint8_t v_tag_3552_; 
v_tag_3552_ = 0;
struct lean_results_1 _res = {v_b_3501_, v_tag_3552_};
return _res;
}
v___jp_3511_:
{
size_t v___x_3513_; size_t v___x_3514_; 
v___x_3513_ = ((size_t)1ULL);
v___x_3514_ = lean_usize_add(v_i_3499_, v___x_3513_);
v_i_3499_ = v___x_3514_;
v_b_3501_ = v_a_3512_;
goto _start;
}
v___jp_3517_:
{
if (lean_ptr_tag(v___y_3518_) == 0)
{
lean_object* v_a_3519_; 
v_a_3519_ = lean_ctor_get(v___y_3518_, 0);
lean_inc(v_a_3519_);
lean_dec_ref_known(v___y_3518_, 1);
v_a_3512_ = v_a_3519_;
goto v___jp_3511_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3518_);
lean_dec_ref(v___y_3518_);
return _res;
}
}
v___jp_3520_:
{
lean_object* v___x_3522_; 
v___x_3522_ = l_Array_append___redArg(v_b_3501_, v_a_3521_);
lean_dec_ref(v_a_3521_);
v_a_3512_ = v___x_3522_;
goto v___jp_3511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6___boxed(lean_object* v_as_3553_, lean_object* v_i_3554_, lean_object* v_stop_3555_, lean_object* v_b_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_){
_start:
{
size_t v_i_boxed_3566_; size_t v_stop_boxed_3567_; lean_object* v_res_3568_; 
v_i_boxed_3566_ = lean_unbox_usize(v_i_3554_);
lean_dec(v_i_3554_);
v_stop_boxed_3567_ = lean_unbox_usize(v_stop_3555_);
lean_dec(v_stop_3555_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6(v_as_3553_, v_i_boxed_3566_, v_stop_boxed_3567_, v_b_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_);
v_res_3568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3568_, 0, _res.v0);
}
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec(v___y_3560_);
lean_dec_ref(v___y_3559_);
lean_dec(v___y_3558_);
lean_dec_ref(v___y_3557_);
lean_dec_ref(v_as_3553_);
return v_res_3568_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1(void){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; 
v___x_3570_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__0));
v___x_3571_ = l_Lean_stringToMessageData(v___x_3570_);
return v___x_3571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_suggestInvariant(lean_object* v_vcs_3587_, lean_object* v_inv_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_){
_start:
{
lean_object* v___y_3598_; uint8_t v___y_3599_; 
lean_inc(v_inv_3588_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_inv_3588_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_);
v___y_3598_ = _res.v0;
v___y_3599_ = _res.v1;
}
if (v___y_3599_ == 0)
{
lean_object* v___y_3600_; uint8_t v___y_3601_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___x_3616_; uint8_t v___x_3617_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__0___redArg(v___y_3598_, v_a_3594_);
v___y_3600_ = _res.v0;
v___y_3601_ = _res.v1;
}
v___x_3616_ = l_Lean_Expr_cleanupAnnotations(v___y_3600_);
v___x_3617_ = l_Lean_Expr_isApp(v___x_3616_);
if (v___x_3617_ == 0)
{
lean_dec_ref(v___x_3616_);
lean_dec(v_inv_3588_);
v___y_3603_ = v_a_3589_;
v___y_3604_ = v_a_3590_;
v___y_3605_ = v_a_3591_;
v___y_3606_ = v_a_3592_;
v___y_3607_ = v_a_3593_;
v___y_3608_ = v_a_3594_;
v___y_3609_ = v_a_3595_;
v___y_3610_ = v_a_3596_;
goto v___jp_3602_;
}
else
{
lean_object* v___x_3618_; uint8_t v___x_3619_; 
v___x_3618_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3616_);
lean_dec_ref(v___x_3616_);
v___x_3619_ = l_Lean_Expr_isApp(v___x_3618_);
if (v___x_3619_ == 0)
{
lean_dec_ref(v___x_3618_);
lean_dec(v_inv_3588_);
v___y_3603_ = v_a_3589_;
v___y_3604_ = v_a_3590_;
v___y_3605_ = v_a_3591_;
v___y_3606_ = v_a_3592_;
v___y_3607_ = v_a_3593_;
v___y_3608_ = v_a_3594_;
v___y_3609_ = v_a_3595_;
v___y_3610_ = v_a_3596_;
goto v___jp_3602_;
}
else
{
lean_object* v___x_3620_; uint8_t v___x_3621_; 
v___x_3620_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3618_);
v___x_3621_ = l_Lean_Expr_isApp(v___x_3620_);
if (v___x_3621_ == 0)
{
lean_dec_ref(v___x_3620_);
lean_dec_ref(v___x_3618_);
lean_dec(v_inv_3588_);
v___y_3603_ = v_a_3589_;
v___y_3604_ = v_a_3590_;
v___y_3605_ = v_a_3591_;
v___y_3606_ = v_a_3592_;
v___y_3607_ = v_a_3593_;
v___y_3608_ = v_a_3594_;
v___y_3609_ = v_a_3595_;
v___y_3610_ = v_a_3596_;
goto v___jp_3602_;
}
else
{
lean_object* v___x_3622_; uint8_t v___x_3623_; 
v___x_3622_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3620_);
v___x_3623_ = l_Lean_Expr_isApp(v___x_3622_);
if (v___x_3623_ == 0)
{
lean_dec_ref(v___x_3622_);
lean_dec_ref(v___x_3620_);
lean_dec_ref(v___x_3618_);
lean_dec(v_inv_3588_);
v___y_3603_ = v_a_3589_;
v___y_3604_ = v_a_3590_;
v___y_3605_ = v_a_3591_;
v___y_3606_ = v_a_3592_;
v___y_3607_ = v_a_3593_;
v___y_3608_ = v_a_3594_;
v___y_3609_ = v_a_3595_;
v___y_3610_ = v_a_3596_;
goto v___jp_3602_;
}
else
{
lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; uint8_t v___x_3629_; 
v___x_3624_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3622_);
v___x_3625_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__0));
v___x_3626_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant_0__Lean_Elab_Tactic_Do_getSPredGoalHypsAndTarget___redArg___closed__2));
v___x_3627_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__2));
v___x_3628_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__3));
v___x_3629_ = l_Lean_Expr_isConstOf(v___x_3624_, v___x_3628_);
if (v___x_3629_ == 0)
{
lean_dec_ref(v___x_3624_);
lean_dec_ref(v___x_3622_);
lean_dec_ref(v___x_3620_);
lean_dec_ref(v___x_3618_);
lean_dec(v_inv_3588_);
v___y_3603_ = v_a_3589_;
v___y_3604_ = v_a_3590_;
v___y_3605_ = v_a_3591_;
v___y_3606_ = v_a_3592_;
v___y_3607_ = v_a_3593_;
v___y_3608_ = v_a_3594_;
v___y_3609_ = v_a_3595_;
v___y_3610_ = v_a_3596_;
goto v___jp_3602_;
}
else
{
lean_object* v_arg_3630_; lean_object* v_arg_3631_; lean_object* v_arg_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v_a_3639_; lean_object* v___x_3651_; lean_object* v___x_3652_; uint8_t v___x_3653_; 
lean_dec(v___y_3600_);
v_arg_3630_ = lean_ctor_get(v___x_3618_, 1);
lean_inc_ref(v_arg_3630_);
lean_dec_ref(v___x_3618_);
v_arg_3631_ = lean_ctor_get(v___x_3620_, 1);
lean_inc_ref(v_arg_3631_);
lean_dec_ref(v___x_3620_);
v_arg_3632_ = lean_ctor_get(v___x_3622_, 1);
lean_inc_ref(v_arg_3632_);
lean_dec_ref(v___x_3622_);
v___x_3633_ = lean_unsigned_to_nat(1u);
v___x_3634_ = l_Lean_Expr_constLevels_x21(v___x_3624_);
lean_dec_ref(v___x_3624_);
v___x_3635_ = lean_unsigned_to_nat(0u);
v___x_3636_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__4));
lean_inc(v___x_3634_);
v___x_3637_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v___x_3634_, v___x_3634_, v___x_3633_, v___x_3636_);
lean_dec(v___x_3634_);
v___x_3651_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__8));
v___x_3652_ = lean_array_get_size(v_vcs_3587_);
v___x_3653_ = lean_nat_dec_lt(v___x_3635_, v___x_3652_);
if (v___x_3653_ == 0)
{
v_a_3639_ = v___x_3651_;
goto v___jp_3638_;
}
else
{
size_t v___x_3654_; size_t v___x_3655_; lean_object* v___y_3656_; uint8_t v___y_3657_; 
v___x_3654_ = ((size_t)0ULL);
v___x_3655_ = lean_usize_of_nat(v___x_3652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__6(v_vcs_3587_, v___x_3654_, v___x_3655_, v___x_3651_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_);
v___y_3656_ = _res.v0;
v___y_3657_ = _res.v1;
}
if (v___y_3657_ == 0)
{
v_a_3639_ = v___y_3656_;
goto v___jp_3638_;
}
else
{
uint8_t v_tag_3658_; 
lean_dec(v___x_3637_);
lean_dec_ref(v_arg_3632_);
lean_dec_ref(v_arg_3631_);
lean_dec_ref(v_arg_3630_);
lean_dec(v_inv_3588_);
v_tag_3658_ = 1;
struct lean_results_1 _res = {v___y_3656_, v_tag_3658_};
return _res;
}
}
v___jp_3638_:
{
lean_object* v___x_3640_; lean_object* v___f_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___f_3648_; 
v___x_3640_ = lean_box(v___x_3629_);
lean_inc_ref(v_arg_3630_);
lean_inc_n(v_inv_3588_, 2);
lean_inc_ref(v_a_3639_);
v___f_3641_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__1___boxed), 15, 5);
lean_closure_set(v___f_3641_, 0, v_a_3639_);
lean_closure_set(v___f_3641_, 1, v_inv_3588_);
lean_closure_set(v___f_3641_, 2, v___x_3640_);
lean_closure_set(v___f_3641_, 3, v___x_3633_);
lean_closure_set(v___f_3641_, 4, v_arg_3630_);
v___x_3642_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__5));
v___x_3643_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__6));
v___x_3644_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_suggestInvariant___closed__7));
v___x_3645_ = l_Lean_mkConst(v___x_3644_, v___x_3637_);
v___x_3646_ = l_Lean_mkAppB(v___x_3645_, v_arg_3632_, v_arg_3631_);
v___x_3647_ = lean_box(v___x_3629_);
v___f_3648_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_suggestInvariant___lam__7___boxed), 22, 13);
lean_closure_set(v___f_3648_, 0, v___x_3643_);
lean_closure_set(v___f_3648_, 1, v___x_3646_);
lean_closure_set(v___f_3648_, 2, v___f_3641_);
lean_closure_set(v___f_3648_, 3, v_a_3639_);
lean_closure_set(v___f_3648_, 4, v_inv_3588_);
lean_closure_set(v___f_3648_, 5, v_arg_3630_);
lean_closure_set(v___f_3648_, 6, v___x_3633_);
lean_closure_set(v___f_3648_, 7, v___x_3647_);
lean_closure_set(v___f_3648_, 8, v___x_3635_);
lean_closure_set(v___f_3648_, 9, v___x_3627_);
lean_closure_set(v___f_3648_, 10, v___x_3625_);
lean_closure_set(v___f_3648_, 11, v___x_3626_);
lean_closure_set(v___f_3648_, 12, v___x_3642_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__5___redArg(v_inv_3588_, v___f_3648_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_);
}
}
}
}
}
}
v___jp_3602_:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3611_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1, &l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1_once, _init_l_Lean_Elab_Tactic_Do_suggestInvariant___closed__1);
v___x_3612_ = l_Lean_MessageData_ofExpr(v___y_3600_);
v___x_3613_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3611_);
lean_ctor_set(v___x_3613_, 1, v___x_3612_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg(v___x_3613_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_);
}
}
else
{
uint8_t v_tag_3659_; 
lean_dec(v_inv_3588_);
v_tag_3659_ = 1;
struct lean_results_1 _res = {v___y_3598_, v_tag_3659_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_suggestInvariant___boxed(lean_object* v_vcs_3660_, lean_object* v_inv_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v_res_3671_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_suggestInvariant(v_vcs_3660_, v_inv_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_);
v_res_3671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3671_, 0, _res.v0);
}
lean_dec(v_a_3669_);
lean_dec_ref(v_a_3668_);
lean_dec(v_a_3667_);
lean_dec_ref(v_a_3666_);
lean_dec(v_a_3665_);
lean_dec_ref(v_a_3664_);
lean_dec(v_a_3663_);
lean_dec_ref(v_a_3662_);
lean_dec_ref(v_vcs_3660_);
return v_res_3671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1(lean_object* v_00_u03b1_3672_, lean_object* v_msg_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___redArg(v_msg_3673_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1___boxed(lean_object* v_00_u03b1_3685_, lean_object* v_msg_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_){
_start:
{
lean_object* v_res_3696_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__1(v_00_u03b1_3685_, v_msg_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v_res_3696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3696_, 0, _res.v0);
}
lean_dec(v___y_3694_);
lean_dec_ref(v___y_3693_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec(v___y_3688_);
lean_dec_ref(v___y_3687_);
return v_res_3696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3(lean_object* v_00_u03b1_3697_, lean_object* v_name_3698_, uint8_t v_bi_3699_, lean_object* v_type_3700_, lean_object* v_k_3701_, uint8_t v_kind_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___redArg(v_name_3698_, v_bi_3699_, v_type_3700_, v_k_3701_, v_kind_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3714_, lean_object* v_name_3715_, lean_object* v_bi_3716_, lean_object* v_type_3717_, lean_object* v_k_3718_, lean_object* v_kind_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_){
_start:
{
uint8_t v_bi_boxed_3729_; uint8_t v_kind_boxed_3730_; lean_object* v_res_3731_; 
v_bi_boxed_3729_ = lean_unbox(v_bi_3716_);
v_kind_boxed_3730_ = lean_unbox(v_kind_3719_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2_spec__3(v_00_u03b1_3714_, v_name_3715_, v_bi_boxed_3729_, v_type_3717_, v_k_3718_, v_kind_boxed_3730_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_);
v_res_3731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3731_, 0, _res.v0);
}
lean_dec(v___y_3727_);
lean_dec_ref(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec(v___y_3721_);
lean_dec_ref(v___y_3720_);
return v_res_3731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2(lean_object* v_00_u03b1_3732_, lean_object* v_name_3733_, lean_object* v_type_3734_, lean_object* v_k_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___redArg(v_name_3733_, v_type_3734_, v_k_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2___boxed(lean_object* v_00_u03b1_3747_, lean_object* v_name_3748_, lean_object* v_type_3749_, lean_object* v_k_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__2(v_00_u03b1_3747_, v_name_3748_, v_type_3749_, v_k_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
v_res_3760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3760_, 0, _res.v0);
}
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
return v_res_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3(lean_object* v_as_3761_, size_t v_sz_3762_, size_t v_i_3763_, lean_object* v_b_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___redArg(v_as_3761_, v_sz_3762_, v_i_3763_, v_b_3764_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3___boxed(lean_object* v_as_3776_, lean_object* v_sz_3777_, lean_object* v_i_3778_, lean_object* v_b_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_){
_start:
{
size_t v_sz_boxed_3789_; size_t v_i_boxed_3790_; lean_object* v_res_3791_; 
v_sz_boxed_3789_ = lean_unbox_usize(v_sz_3777_);
lean_dec(v_sz_3777_);
v_i_boxed_3790_ = lean_unbox_usize(v_i_3778_);
lean_dec(v_i_3778_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__3(v_as_3776_, v_sz_boxed_3789_, v_i_boxed_3790_, v_b_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_);
v_res_3791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3791_, 0, _res.v0);
}
lean_dec(v___y_3787_);
lean_dec_ref(v___y_3786_);
lean_dec(v___y_3785_);
lean_dec_ref(v___y_3784_);
lean_dec(v___y_3783_);
lean_dec_ref(v___y_3782_);
lean_dec(v___y_3781_);
lean_dec_ref(v___y_3780_);
lean_dec_ref(v_as_3776_);
return v_res_3791_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4(lean_object* v_as_3792_, size_t v_sz_3793_, size_t v_i_3794_, lean_object* v_b_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___redArg(v_as_3792_, v_sz_3793_, v_i_3794_, v_b_3795_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4___boxed(lean_object* v_as_3807_, lean_object* v_sz_3808_, lean_object* v_i_3809_, lean_object* v_b_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
size_t v_sz_boxed_3820_; size_t v_i_boxed_3821_; lean_object* v_res_3822_; 
v_sz_boxed_3820_ = lean_unbox_usize(v_sz_3808_);
lean_dec(v_sz_3808_);
v_i_boxed_3821_ = lean_unbox_usize(v_i_3809_);
lean_dec(v_i_3809_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_suggestInvariant_spec__4(v_as_3807_, v_sz_boxed_3820_, v_i_boxed_3821_, v_b_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_);
v_res_3822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3822_, 0, _res.v0);
}
lean_dec(v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec(v___y_3816_);
lean_dec_ref(v___y_3815_);
lean_dec(v___y_3814_);
lean_dec_ref(v___y_3813_);
lean_dec(v___y_3812_);
lean_dec_ref(v___y_3811_);
lean_dec_ref(v_as_3807_);
return v_res_3822_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Mem(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* initialize_Std_Tactic_Do(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Mem(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_VCGen_SuggestInvariant(builtin);
}
#ifdef __cplusplus
}
#endif
