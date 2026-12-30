// Lean compiler output
// Module: Lean.Elab.Tactic.Do.ProofMode.MGoal
// Imports: public import Std.Do.SPred.DerivedLaws public import Std.Tactic.Do.ProofMode public import Lean.Elab.Tactic.Basic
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNaryArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
extern lean_object* l_Lean_SubExpr_Pos_root;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uniq"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 18, 161, 16, 33, 3, 130, 7)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SPred"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 183, 133, 62, 214, 202, 136, 98)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_isPure_x3f(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "emptyHyp"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 250, 151, 172, 110, 227, 35, 108)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "and"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 97, 27, 109, 96, 85, 230, 202)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "true_and"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 45, 192, 15, 224, 238, 244, 30)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "and_true"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(96, 80, 32, 98, 134, 56, 69, 160)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bientails"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__4_value),LEAN_SCALAR_PTR_LITERAL(201, 51, 221, 5, 242, 131, 169, 118)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__5_value),LEAN_SCALAR_PTR_LITERAL(6, 95, 37, 108, 69, 205, 235, 200)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__0_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "MGoalEntails"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 32, 213, 253, 69, 208, 115, 14)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(203, 9, 83, 52, 40, 85, 31, 178)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Not in proof mode"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "entails"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 181, 97, 38, 147, 213, 38, 7)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Elab.Tactic.Do.ProofMode.MGoal"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 95, .m_capacity = 95, .m_length = 94, .m_data = "_private.Lean.Elab.Tactic.Do.ProofMode.MGoal.0.Lean.Elab.Tactic.Do.ProofMode.MGoal.findHyp\?.go"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "MGoal.findHyp\?: hypothesis without proper metadata: {e}"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "stray checkHasType "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 96, .m_capacity = 96, .m_length = 95, .m_data = "checkHasType: the expression's inferred type and its expected type did not match.\n\n      expr: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "\n\n      has inferred type: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "\n\n      but the expected type was: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_checkHasType(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_checkProof(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_checkProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_go(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_betaPreservingHypNames(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_betaPreservingHypNames___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Ambient state list not a cons "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_dropStateList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_dropStateList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "mrename_i: Could not find inaccessible hypotheses for "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "MGoalHypMarker"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 32, 213, 253, 69, 208, 115, 14)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 11, 247, 78, 187, 24, 251, 112)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(lean_object* v_x_9_){
_start:
{
if (lean_ptr_tag(v_x_9_) == 10)
{
lean_object* v_data_10_; 
v_data_10_ = lean_ctor_get(v_x_9_, 0);
lean_inc(v_data_10_);
if (lean_obj_tag(v_data_10_) == 1)
{
lean_object* v_head_11_; lean_object* v_fst_12_; 
v_head_11_ = lean_ctor_get(v_data_10_, 0);
lean_inc(v_head_11_);
v_fst_12_ = lean_ctor_get(v_head_11_, 0);
lean_inc(v_fst_12_);
if (lean_obj_tag(v_fst_12_) == 1)
{
lean_object* v_pre_13_; 
v_pre_13_ = lean_ctor_get(v_fst_12_, 0);
if (lean_obj_tag(v_pre_13_) == 0)
{
lean_object* v_expr_14_; lean_object* v_tail_15_; lean_object* v_snd_16_; lean_object* v_str_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v_expr_14_ = lean_ctor_get(v_x_9_, 1);
lean_inc_ref(v_expr_14_);
lean_dec_ref_known(v_x_9_, 2);
v_tail_15_ = lean_ctor_get(v_data_10_, 1);
lean_inc(v_tail_15_);
lean_dec_ref_known(v_data_10_, 2);
v_snd_16_ = lean_ctor_get(v_head_11_, 1);
lean_inc(v_snd_16_);
lean_dec(v_head_11_);
v_str_17_ = lean_ctor_get(v_fst_12_, 1);
lean_inc_ref(v_str_17_);
lean_dec_ref_known(v_fst_12_, 2);
v___x_18_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation___closed__0));
v___x_19_ = lean_string_dec_eq(v_str_17_, v___x_18_);
lean_dec_ref(v_str_17_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; 
lean_dec(v_snd_16_);
lean_dec(v_tail_15_);
lean_dec_ref(v_expr_14_);
v___x_20_ = lean_box(0);
return v___x_20_;
}
else
{
if (lean_obj_tag(v_snd_16_) == 2)
{
if (lean_obj_tag(v_tail_15_) == 1)
{
lean_object* v_head_21_; lean_object* v_fst_22_; 
v_head_21_ = lean_ctor_get(v_tail_15_, 0);
lean_inc(v_head_21_);
v_fst_22_ = lean_ctor_get(v_head_21_, 0);
lean_inc(v_fst_22_);
if (lean_obj_tag(v_fst_22_) == 1)
{
lean_object* v_pre_23_; 
v_pre_23_ = lean_ctor_get(v_fst_22_, 0);
if (lean_obj_tag(v_pre_23_) == 0)
{
lean_object* v_v_24_; lean_object* v_tail_25_; lean_object* v_snd_26_; lean_object* v_str_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v_v_24_ = lean_ctor_get(v_snd_16_, 0);
lean_inc(v_v_24_);
lean_dec_ref_known(v_snd_16_, 1);
v_tail_25_ = lean_ctor_get(v_tail_15_, 1);
lean_inc(v_tail_25_);
lean_dec_ref_known(v_tail_15_, 2);
v_snd_26_ = lean_ctor_get(v_head_21_, 1);
lean_inc(v_snd_26_);
lean_dec(v_head_21_);
v_str_27_ = lean_ctor_get(v_fst_22_, 1);
lean_inc_ref(v_str_27_);
lean_dec_ref_known(v_fst_22_, 2);
v___x_28_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation___closed__0));
v___x_29_ = lean_string_dec_eq(v_str_27_, v___x_28_);
lean_dec_ref(v_str_27_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; 
lean_dec(v_snd_26_);
lean_dec(v_tail_25_);
lean_dec(v_v_24_);
lean_dec_ref(v_expr_14_);
v___x_30_ = lean_box(0);
return v___x_30_;
}
else
{
if (lean_obj_tag(v_snd_26_) == 2)
{
if (lean_obj_tag(v_tail_25_) == 0)
{
lean_object* v_v_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_39_; 
v_v_31_ = lean_ctor_get(v_snd_26_, 0);
v_isSharedCheck_39_ = !lean_is_exclusive(v_snd_26_);
if (v_isSharedCheck_39_ == 0)
{
v___x_33_ = v_snd_26_;
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_v_31_);
lean_dec(v_snd_26_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_35_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_35_, 0, v_v_24_);
lean_ctor_set(v___x_35_, 1, v_v_31_);
lean_ctor_set(v___x_35_, 2, v_expr_14_);
if (v_isShared_34_ == 0)
{
lean_ctor_set_tag(v___x_33_, 1);
lean_ctor_set(v___x_33_, 0, v___x_35_);
v___x_37_ = v___x_33_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
else
{
lean_object* v___x_40_; 
lean_dec_ref_known(v_snd_26_, 1);
lean_dec(v_tail_25_);
lean_dec(v_v_24_);
lean_dec_ref(v_expr_14_);
v___x_40_ = lean_box(0);
return v___x_40_;
}
}
else
{
lean_object* v___x_41_; 
lean_dec(v_snd_26_);
lean_dec(v_tail_25_);
lean_dec(v_v_24_);
lean_dec_ref(v_expr_14_);
v___x_41_ = lean_box(0);
return v___x_41_;
}
}
}
else
{
lean_object* v___x_42_; 
lean_dec_ref_known(v_fst_22_, 2);
lean_dec(v_head_21_);
lean_dec_ref_known(v_tail_15_, 2);
lean_dec_ref_known(v_snd_16_, 1);
lean_dec_ref(v_expr_14_);
v___x_42_ = lean_box(0);
return v___x_42_;
}
}
else
{
lean_object* v___x_43_; 
lean_dec(v_fst_22_);
lean_dec(v_head_21_);
lean_dec_ref_known(v_tail_15_, 2);
lean_dec_ref_known(v_snd_16_, 1);
lean_dec_ref(v_expr_14_);
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
else
{
lean_object* v___x_44_; 
lean_dec_ref_known(v_snd_16_, 1);
lean_dec(v_tail_15_);
lean_dec_ref(v_expr_14_);
v___x_44_ = lean_box(0);
return v___x_44_;
}
}
else
{
lean_object* v___x_45_; 
lean_dec(v_snd_16_);
lean_dec(v_tail_15_);
lean_dec_ref(v_expr_14_);
v___x_45_ = lean_box(0);
return v___x_45_;
}
}
}
else
{
lean_object* v___x_46_; 
lean_dec_ref_known(v_fst_12_, 2);
lean_dec_ref_known(v_data_10_, 2);
lean_dec(v_head_11_);
lean_dec_ref_known(v_x_9_, 2);
v___x_46_ = lean_box(0);
return v___x_46_;
}
}
else
{
lean_object* v___x_47_; 
lean_dec(v_fst_12_);
lean_dec_ref_known(v_data_10_, 2);
lean_dec(v_head_11_);
lean_dec_ref_known(v_x_9_, 2);
v___x_47_ = lean_box(0);
return v___x_47_;
}
}
else
{
lean_object* v___x_48_; 
lean_dec_ref_known(v_x_9_, 2);
lean_dec(v_data_10_);
v___x_48_ = lean_box(0);
return v___x_48_;
}
}
else
{
lean_object* v___x_49_; 
lean_dec_ref(v_x_9_);
v___x_49_ = lean_box(0);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(lean_object* v_hyp_50_){
_start:
{
lean_object* v_name_51_; lean_object* v_uniq_52_; lean_object* v_p_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v_name_51_ = lean_ctor_get(v_hyp_50_, 0);
lean_inc(v_name_51_);
v_uniq_52_ = lean_ctor_get(v_hyp_50_, 1);
lean_inc(v_uniq_52_);
v_p_53_ = lean_ctor_get(v_hyp_50_, 2);
lean_inc_ref(v_p_53_);
lean_dec_ref(v_hyp_50_);
v___x_54_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_nameAnnotation));
v___x_55_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_55_, 0, v_name_51_);
v___x_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_54_);
lean_ctor_set(v___x_56_, 1, v___x_55_);
v___x_57_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_uniqAnnotation));
v___x_58_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_58_, 0, v_uniq_52_);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_57_);
lean_ctor_set(v___x_59_, 1, v___x_58_);
v___x_60_ = lean_box(0);
v___x_61_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_59_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_56_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
v___x_63_ = l_Lean_Expr_mdata___override(v___x_62_, v_p_53_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType(lean_object* v_u_71_, lean_object* v_00_u03c3s_72_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_73_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__3));
v___x_74_ = lean_box(0);
v___x_75_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_75_, 0, v_u_71_);
lean_ctor_set(v___x_75_, 1, v___x_74_);
v___x_76_ = l_Lean_mkConst(v___x_73_, v___x_75_);
v___x_77_ = l_Lean_Expr_app___override(v___x_76_, v_00_u03c3s_72_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(lean_object* v_u_84_, lean_object* v_00_u03c3s_85_, lean_object* v_p_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_87_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__1));
v___x_88_ = lean_box(0);
v___x_89_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_89_, 0, v_u_84_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
v___x_90_ = l_Lean_mkConst(v___x_87_, v___x_89_);
v___x_91_ = l_Lean_mkAppB(v___x_90_, v_00_u03c3s_85_, v_p_86_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_isPure_x3f(lean_object* v_x_92_){
_start:
{
if (lean_ptr_tag(v_x_92_) == 5)
{
lean_object* v_fn_93_; 
v_fn_93_ = lean_ctor_get(v_x_92_, 0);
lean_inc_ref(v_fn_93_);
if (lean_ptr_tag(v_fn_93_) == 5)
{
lean_object* v_fn_94_; 
v_fn_94_ = lean_ctor_get(v_fn_93_, 0);
lean_inc_ref(v_fn_94_);
if (lean_ptr_tag(v_fn_94_) == 4)
{
lean_object* v_declName_95_; 
v_declName_95_ = lean_ctor_get(v_fn_94_, 0);
lean_inc(v_declName_95_);
if (lean_obj_tag(v_declName_95_) == 1)
{
lean_object* v_pre_96_; 
v_pre_96_ = lean_ctor_get(v_declName_95_, 0);
lean_inc(v_pre_96_);
if (lean_obj_tag(v_pre_96_) == 1)
{
lean_object* v_pre_97_; 
v_pre_97_ = lean_ctor_get(v_pre_96_, 0);
lean_inc(v_pre_97_);
if (lean_obj_tag(v_pre_97_) == 1)
{
lean_object* v_pre_98_; 
v_pre_98_ = lean_ctor_get(v_pre_97_, 0);
lean_inc(v_pre_98_);
if (lean_obj_tag(v_pre_98_) == 1)
{
lean_object* v_pre_99_; 
v_pre_99_ = lean_ctor_get(v_pre_98_, 0);
if (lean_obj_tag(v_pre_99_) == 0)
{
lean_object* v_arg_100_; lean_object* v_arg_101_; lean_object* v_us_102_; lean_object* v_str_103_; lean_object* v_str_104_; lean_object* v_str_105_; lean_object* v_str_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v_arg_100_ = lean_ctor_get(v_x_92_, 1);
lean_inc_ref(v_arg_100_);
lean_dec_ref_known(v_x_92_, 2);
v_arg_101_ = lean_ctor_get(v_fn_93_, 1);
lean_inc_ref(v_arg_101_);
lean_dec_ref_known(v_fn_93_, 2);
v_us_102_ = lean_ctor_get(v_fn_94_, 1);
lean_inc(v_us_102_);
lean_dec_ref_known(v_fn_94_, 2);
v_str_103_ = lean_ctor_get(v_declName_95_, 1);
lean_inc_ref(v_str_103_);
lean_dec_ref_known(v_declName_95_, 2);
v_str_104_ = lean_ctor_get(v_pre_96_, 1);
lean_inc_ref(v_str_104_);
lean_dec_ref_known(v_pre_96_, 2);
v_str_105_ = lean_ctor_get(v_pre_97_, 1);
lean_inc_ref(v_str_105_);
lean_dec_ref_known(v_pre_97_, 2);
v_str_106_ = lean_ctor_get(v_pre_98_, 1);
lean_inc_ref(v_str_106_);
lean_dec_ref_known(v_pre_98_, 2);
v___x_107_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__0));
v___x_108_ = lean_string_dec_eq(v_str_106_, v___x_107_);
lean_dec_ref(v_str_106_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; 
lean_dec_ref(v_str_105_);
lean_dec_ref(v_str_104_);
lean_dec_ref(v_str_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_109_ = lean_box(0);
return v___x_109_;
}
else
{
lean_object* v___x_110_; uint8_t v___x_111_; 
v___x_110_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__1));
v___x_111_ = lean_string_dec_eq(v_str_105_, v___x_110_);
lean_dec_ref(v_str_105_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
lean_dec_ref(v_str_104_);
lean_dec_ref(v_str_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_112_ = lean_box(0);
return v___x_112_;
}
else
{
lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_113_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkType___closed__2));
v___x_114_ = lean_string_dec_eq(v_str_104_, v___x_113_);
lean_dec_ref(v_str_104_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; 
lean_dec_ref(v_str_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_115_ = lean_box(0);
return v___x_115_;
}
else
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure___closed__0));
v___x_117_ = lean_string_dec_eq(v_str_103_, v___x_116_);
lean_dec_ref(v_str_103_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; 
lean_dec(v_us_102_);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_118_ = lean_box(0);
return v___x_118_;
}
else
{
if (lean_obj_tag(v_us_102_) == 1)
{
lean_object* v_tail_119_; 
v_tail_119_ = lean_ctor_get(v_us_102_, 1);
if (lean_obj_tag(v_tail_119_) == 0)
{
lean_object* v_head_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_129_; 
v_head_120_ = lean_ctor_get(v_us_102_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v_us_102_);
if (v_isSharedCheck_129_ == 0)
{
lean_object* v_unused_130_; 
v_unused_130_ = lean_ctor_get(v_us_102_, 1);
lean_dec(v_unused_130_);
v___x_122_ = v_us_102_;
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_head_120_);
lean_dec(v_us_102_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_125_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set_tag(v___x_122_, 0);
lean_ctor_set(v___x_122_, 1, v_arg_100_);
lean_ctor_set(v___x_122_, 0, v_arg_101_);
v___x_125_ = v___x_122_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_arg_101_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_arg_100_);
v___x_125_ = v_reuseFailAlloc_128_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_126_, 0, v_head_120_);
lean_ctor_set(v___x_126_, 1, v___x_125_);
v___x_127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
return v___x_127_;
}
}
}
else
{
lean_object* v___x_131_; 
lean_dec_ref_known(v_us_102_, 2);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_131_ = lean_box(0);
return v___x_131_;
}
}
else
{
lean_object* v___x_132_; 
lean_dec(v_us_102_);
lean_dec_ref(v_arg_101_);
lean_dec_ref(v_arg_100_);
v___x_132_ = lean_box(0);
return v___x_132_;
}
}
}
}
}
}
else
{
lean_object* v___x_133_; 
lean_dec_ref_known(v_pre_98_, 2);
lean_dec_ref_known(v_pre_97_, 2);
lean_dec_ref_known(v_pre_96_, 2);
lean_dec_ref_known(v_declName_95_, 2);
lean_dec_ref_known(v_fn_94_, 2);
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref_known(v_x_92_, 2);
v___x_133_ = lean_box(0);
return v___x_133_;
}
}
else
{
lean_object* v___x_134_; 
lean_dec_ref_known(v_pre_97_, 2);
lean_dec(v_pre_98_);
lean_dec_ref_known(v_pre_96_, 2);
lean_dec_ref_known(v_declName_95_, 2);
lean_dec_ref_known(v_fn_94_, 2);
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref_known(v_x_92_, 2);
v___x_134_ = lean_box(0);
return v___x_134_;
}
}
else
{
lean_object* v___x_135_; 
lean_dec_ref_known(v_pre_96_, 2);
lean_dec(v_pre_97_);
lean_dec_ref_known(v_declName_95_, 2);
lean_dec_ref_known(v_fn_94_, 2);
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref_known(v_x_92_, 2);
v___x_135_ = lean_box(0);
return v___x_135_;
}
}
else
{
lean_object* v___x_136_; 
lean_dec_ref_known(v_declName_95_, 2);
lean_dec(v_pre_96_);
lean_dec_ref_known(v_fn_94_, 2);
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref_known(v_x_92_, 2);
v___x_136_ = lean_box(0);
return v___x_136_;
}
}
else
{
lean_object* v___x_137_; 
lean_dec(v_declName_95_);
lean_dec_ref_known(v_fn_94_, 2);
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref_known(v_x_92_, 2);
v___x_137_ = lean_box(0);
return v___x_137_;
}
}
else
{
lean_object* v___x_138_; 
lean_dec_ref_known(v_fn_93_, 2);
lean_dec_ref(v_fn_94_);
lean_dec_ref_known(v_x_92_, 2);
v___x_138_ = lean_box(0);
return v___x_138_;
}
}
else
{
lean_object* v___x_139_; 
lean_dec_ref(v_fn_93_);
lean_dec_ref_known(v_x_92_, 2);
v___x_139_ = lean_box(0);
return v___x_139_;
}
}
else
{
lean_object* v___x_140_; 
lean_dec_ref(v_x_92_);
v___x_140_ = lean_box(0);
return v___x_140_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_box(0);
v___x_149_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__1));
v___x_150_ = l_Lean_mkConst(v___x_149_, v___x_148_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp(lean_object* v_u_151_, lean_object* v_00_u03c3s_152_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_153_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName));
v___x_154_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2, &l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__2);
v___x_155_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkPure(v_u_151_, v_00_u03c3s_152_, v___x_154_);
v___x_156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_156_, 0, v___x_153_);
lean_ctor_set(v___x_156_, 1, v___x_153_);
lean_ctor_set(v___x_156_, 2, v___x_155_);
v___x_157_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(lean_object* v_e_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_e_158_);
if (!lean_is_scalar(v___x_159_))
{
lean_object* v_val_161_; lean_object* v_name_162_; lean_object* v_p_163_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_val_161_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_val_161_);
lean_dec_ref_known(v___x_159_, 1);
v_name_162_ = lean_ctor_get(v_val_161_, 0);
lean_inc(v_name_162_);
v_p_163_ = lean_ctor_get(v_val_161_, 2);
lean_inc_ref(v_p_163_);
lean_dec(v_val_161_);
v___x_196_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_emptyHypName));
v___x_197_ = lean_name_eq(v_name_162_, v___x_196_);
if (v___x_197_ == 0)
{
uint8_t v___x_198_; 
v___x_198_ = l_Lean_Name_hasMacroScopes(v_name_162_);
lean_dec(v_name_162_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; 
lean_dec_ref(v_p_163_);
v___x_199_ = lean_box(0);
return v___x_199_;
}
else
{
goto v___jp_164_;
}
}
else
{
lean_dec(v_name_162_);
goto v___jp_164_;
}
v___jp_164_:
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_isPure_x3f(v_p_163_);
if (!lean_is_scalar(v___x_165_))
{
lean_object* v_val_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_195_; 
v_val_167_ = lean_ctor_get(v___x_165_, 0);
v_isSharedCheck_195_ = !lean_is_exclusive(v___x_165_);
if (v_isSharedCheck_195_ == 0)
{
v___x_169_ = v___x_165_;
v_isShared_170_ = v_isSharedCheck_195_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_val_167_);
lean_dec(v___x_165_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_195_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_snd_171_; lean_object* v_snd_172_; 
v_snd_171_ = lean_ctor_get(v_val_167_, 1);
lean_inc(v_snd_171_);
v_snd_172_ = lean_ctor_get(v_snd_171_, 1);
if (lean_obj_tag(v_snd_172_) == 4)
{
lean_object* v_declName_173_; 
v_declName_173_ = lean_ctor_get(v_snd_172_, 0);
lean_inc(v_declName_173_);
if (lean_obj_tag(v_declName_173_) == 1)
{
lean_object* v_pre_174_; 
v_pre_174_ = lean_ctor_get(v_declName_173_, 0);
if (lean_obj_tag(v_pre_174_) == 0)
{
lean_object* v_fst_175_; lean_object* v_fst_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_190_; 
v_fst_175_ = lean_ctor_get(v_val_167_, 0);
lean_inc(v_fst_175_);
lean_dec(v_val_167_);
v_fst_176_ = lean_ctor_get(v_snd_171_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v_snd_171_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; 
v_unused_191_ = lean_ctor_get(v_snd_171_, 1);
lean_dec(v_unused_191_);
v___x_178_ = v_snd_171_;
v_isShared_179_ = v_isSharedCheck_190_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_fst_176_);
lean_dec(v_snd_171_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_190_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_str_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_str_180_ = lean_ctor_get(v_declName_173_, 1);
lean_inc_ref(v_str_180_);
lean_dec_ref_known(v_declName_173_, 2);
v___x_181_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp___closed__0));
v___x_182_ = lean_string_dec_eq(v_str_180_, v___x_181_);
lean_dec_ref(v_str_180_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; 
lean_del_object(v___x_178_);
lean_dec(v_fst_176_);
lean_dec(v_fst_175_);
lean_del_object(v___x_169_);
v___x_183_ = lean_box(0);
return v___x_183_;
}
else
{
lean_object* v___x_185_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 1, v_fst_176_);
lean_ctor_set(v___x_178_, 0, v_fst_175_);
v___x_185_ = v___x_178_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_fst_175_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_fst_176_);
v___x_185_ = v_reuseFailAlloc_189_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_185_);
v___x_187_ = v___x_169_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_185_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
}
}
else
{
lean_object* v___x_192_; 
lean_dec_ref_known(v_declName_173_, 2);
lean_dec(v_snd_171_);
lean_del_object(v___x_169_);
lean_dec(v_val_167_);
v___x_192_ = lean_box(0);
return v___x_192_;
}
}
else
{
lean_object* v___x_193_; 
lean_dec(v_declName_173_);
lean_dec(v_snd_171_);
lean_del_object(v___x_169_);
lean_dec(v_val_167_);
v___x_193_ = lean_box(0);
return v___x_193_;
}
}
else
{
lean_object* v___x_194_; 
lean_dec(v_snd_171_);
lean_del_object(v___x_169_);
lean_dec(v_val_167_);
v___x_194_ = lean_box(0);
return v___x_194_;
}
}
}
else
{
lean_object* v___x_166_; 
v___x_166_ = lean_box(0);
return v___x_166_;
}
}
}
else
{
lean_object* v___x_160_; 
v___x_160_ = lean_box(0);
return v___x_160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct(lean_object* v_pos_200_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = lean_unsigned_to_nat(3u);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_201_, v___x_202_, v_pos_200_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct___boxed(lean_object* v_pos_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct(v_pos_204_);
lean_dec(v_pos_204_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct(lean_object* v_pos_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_unsigned_to_nat(3u);
v___x_208_ = lean_unsigned_to_nat(2u);
v___x_209_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_207_, v___x_208_, v_pos_206_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct___boxed(lean_object* v_pos_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct(v_pos_210_);
lean_dec(v_pos_210_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(lean_object* v_u_218_, lean_object* v_00_u03c3s_219_, lean_object* v_lhs_220_, lean_object* v_rhs_221_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_222_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1));
v___x_223_ = lean_box(0);
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v_u_218_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
v___x_225_ = l_Lean_mkConst(v___x_222_, v___x_224_);
v___x_226_ = l_Lean_mkApp3(v___x_225_, v_00_u03c3s_219_, v_lhs_220_, v_rhs_221_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd(lean_object* v_u_247_, lean_object* v_00_u03c3s_248_, lean_object* v_lhs_249_, lean_object* v_rhs_250_){
_start:
{
lean_object* v___x_251_; 
lean_inc_ref(v_lhs_249_);
v___x_251_ = l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(v_lhs_249_);
if (lean_obj_tag(v___x_251_) == 1)
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
lean_dec_ref_known(v___x_251_, 1);
lean_dec_ref(v_lhs_249_);
v___x_252_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__1));
v___x_253_ = lean_box(0);
v___x_254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_254_, 0, v_u_247_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v___x_255_ = l_Lean_mkConst(v___x_252_, v___x_254_);
lean_inc_ref(v_rhs_250_);
v___x_256_ = l_Lean_mkAppB(v___x_255_, v_00_u03c3s_248_, v_rhs_250_);
v___x_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_257_, 0, v_rhs_250_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; 
lean_dec(v___x_251_);
lean_inc_ref(v_rhs_250_);
v___x_258_ = l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(v_rhs_250_);
if (lean_obj_tag(v___x_258_) == 1)
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
lean_dec_ref_known(v___x_258_, 1);
lean_dec_ref(v_rhs_250_);
v___x_259_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__3));
v___x_260_ = lean_box(0);
v___x_261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_261_, 0, v_u_247_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
v___x_262_ = l_Lean_mkConst(v___x_259_, v___x_261_);
lean_inc_ref(v_lhs_249_);
v___x_263_ = l_Lean_mkAppB(v___x_262_, v_00_u03c3s_248_, v_lhs_249_);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v_lhs_249_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
return v___x_264_;
}
else
{
lean_object* v_result_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
lean_dec(v___x_258_);
lean_inc_ref(v_00_u03c3s_248_);
lean_inc(v_u_247_);
v_result_265_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_u_247_, v_00_u03c3s_248_, v_lhs_249_, v_rhs_250_);
v___x_266_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd___closed__6));
v___x_267_ = lean_box(0);
v___x_268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_268_, 0, v_u_247_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
v___x_269_ = l_Lean_mkConst(v___x_266_, v___x_268_);
lean_inc_ref(v_result_265_);
v___x_270_ = l_Lean_mkAppB(v___x_269_, v_00_u03c3s_248_, v_result_265_);
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v_result_265_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType(lean_object* v_u_275_){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_276_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkType___closed__1));
v___x_277_ = l_Lean_Level_succ___override(v_u_275_);
v___x_278_ = lean_box(0);
lean_inc(v___x_277_);
v___x_279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = l_Lean_mkConst(v___x_276_, v___x_279_);
v___x_281_ = l_Lean_mkSort(v___x_277_);
v___x_282_ = l_Lean_Expr_app___override(v___x_280_, v___x_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil(lean_object* v_u_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_288_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkNil___closed__1));
v___x_289_ = l_Lean_Level_succ___override(v_u_287_);
v___x_290_ = lean_box(0);
lean_inc(v___x_289_);
v___x_291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_289_);
lean_ctor_set(v___x_291_, 1, v___x_290_);
v___x_292_ = l_Lean_mkConst(v___x_288_, v___x_291_);
v___x_293_ = l_Lean_mkSort(v___x_289_);
v___x_294_ = l_Lean_Expr_app___override(v___x_292_, v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons(lean_object* v_u_299_, lean_object* v_hd_300_, lean_object* v_tl_301_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_302_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1));
v___x_303_ = l_Lean_Level_succ___override(v_u_299_);
v___x_304_ = lean_box(0);
lean_inc(v___x_303_);
v___x_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = l_Lean_mkConst(v___x_302_, v___x_305_);
v___x_307_ = l_Lean_mkSort(v___x_303_);
v___x_308_ = l_Lean_mkApp3(v___x_306_, v___x_307_, v_hd_300_, v_tl_301_);
return v___x_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg(lean_object* v_a_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_fst_315_; lean_object* v_snd_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_342_; 
v_fst_315_ = lean_ctor_get(v_a_309_, 0);
v_snd_316_ = lean_ctor_get(v_a_309_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_a_309_);
if (v_isSharedCheck_342_ == 0)
{
v___x_318_ = v_a_309_;
v_isShared_319_ = v_isSharedCheck_342_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_snd_316_);
lean_inc(v_fst_315_);
lean_dec(v_a_309_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_342_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_320_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1));
v___x_321_ = lean_unsigned_to_nat(3u);
v___x_322_ = l_Lean_Expr_isAppOfArity(v_fst_315_, v___x_320_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_324_; 
if (v_isShared_319_ == 0)
{
v___x_324_ = v___x_318_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_fst_315_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_snd_316_);
v___x_324_ = v_reuseFailAlloc_326_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
uint8_t v_tag_325_; 
v_tag_325_ = 0;
struct lean_results_1 _res = {v___x_324_, v_tag_325_};
return _res;
}
}
else
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___y_334_; uint8_t v___y_335_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_nat_add(v_snd_316_, v___x_327_);
lean_dec(v_snd_316_);
v___x_329_ = lean_unsigned_to_nat(2u);
v___x_330_ = l_Lean_Expr_getAppNumArgs(v_fst_315_);
v___x_331_ = lean_nat_sub(v___x_330_, v___x_329_);
lean_dec(v___x_330_);
v___x_332_ = lean_nat_sub(v___x_331_, v___x_327_);
lean_dec(v___x_331_);
v___x_333_ = l_Lean_Expr_getRevArg_x21(v_fst_315_, v___x_332_);
lean_dec(v_fst_315_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v___x_333_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
if (v___y_335_ == 0)
{
lean_object* v___x_337_; 
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v___x_328_);
lean_ctor_set(v___x_318_, 0, v___y_334_);
v___x_337_ = v___x_318_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___y_334_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v___x_328_);
v___x_337_ = v_reuseFailAlloc_340_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
v_a_309_ = v___x_337_;
goto _start;
}
}
else
{
uint8_t v_tag_341_; 
lean_dec(v___x_328_);
lean_del_object(v___x_318_);
v_tag_341_ = 1;
struct lean_results_1 _res = {v___y_334_, v_tag_341_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg___boxed(lean_object* v_a_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg(v_a_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
return v_res_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length(lean_object* v_00_u03c3s_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
lean_object* v___y_356_; uint8_t v___y_357_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_00_u03c3s_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v___y_356_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg(v___x_359_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v_snd_362_; uint8_t v_tag_363_; 
v_snd_362_ = lean_ctor_get(v___y_360_, 1);
lean_inc(v_snd_362_);
lean_dec(v___y_360_);
v_tag_363_ = 0;
struct lean_results_1 _res = {v_snd_362_, v_tag_363_};
return _res;
}
else
{
uint8_t v_tag_364_; 
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_365_; 
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_365_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length___boxed(lean_object* v_00_u03c3s_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length(v_00_u03c3s_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0(lean_object* v_inst_373_, lean_object* v_a_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___redArg(v_a_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0___boxed(lean_object* v_inst_382_, lean_object* v_a_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_Do_ProofMode_TypeList_length_spec__0(v_inst_382_, v_a_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(lean_object* v_e_390_){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_391_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21___closed__1));
v___x_392_ = lean_unsigned_to_nat(3u);
v___x_393_ = l_Lean_Expr_isAppOfArity(v_e_390_, v___x_391_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; 
v___x_394_ = lean_box(0);
return v___x_394_;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_395_ = lean_box(0);
v___x_396_ = l_Lean_Expr_appFn_x21(v_e_390_);
v___x_397_ = l_Lean_Expr_appFn_x21(v___x_396_);
v___x_398_ = l_Lean_Expr_appArg_x21(v___x_397_);
lean_dec_ref(v___x_397_);
v___x_399_ = l_Lean_Expr_appArg_x21(v___x_396_);
lean_dec_ref(v___x_396_);
v___x_400_ = l_Lean_Expr_appArg_x21(v_e_390_);
v___x_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_399_);
lean_ctor_set(v___x_401_, 1, v___x_400_);
v___x_402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_398_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
v___x_403_ = l_Lean_Expr_getAppFn(v_e_390_);
v___x_404_ = l_Lean_Expr_constLevels_x21(v___x_403_);
lean_dec_ref(v___x_403_);
v___x_405_ = lean_unsigned_to_nat(0u);
v___x_406_ = l_List_get_x21Internal___redArg(v___x_395_, v___x_404_, v___x_405_);
lean_dec(v___x_404_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___x_402_);
v___x_408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f___boxed(lean_object* v_e_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(v_e_409_);
lean_dec_ref(v_e_409_);
return v_res_410_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = lean_box(0);
v___x_415_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__1));
v___x_416_ = l_Lean_Expr_const___override(v___x_415_, v___x_414_);
return v___x_416_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_417_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2, &l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__2);
v___x_418_ = lean_box(0);
v___x_419_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
lean_ctor_set(v___x_419_, 1, v___x_417_);
lean_ctor_set(v___x_419_, 2, v___x_417_);
lean_ctor_set(v___x_419_, 3, v___x_417_);
return v___x_419_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default(void){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default___closed__3);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal(void){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default;
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f(lean_object* v_expr_429_){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_430_ = l_Lean_Expr_consumeMData(v_expr_429_);
v___x_431_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2));
v___x_432_ = lean_unsigned_to_nat(3u);
v___x_433_ = l_Lean_Expr_isAppOfArity(v___x_430_, v___x_431_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; 
lean_dec_ref(v___x_430_);
v___x_434_ = lean_box(0);
return v___x_434_;
}
else
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_435_ = lean_box(0);
v___x_436_ = l_Lean_Expr_appFn_x21(v___x_430_);
v___x_437_ = l_Lean_Expr_appFn_x21(v___x_436_);
v___x_438_ = l_Lean_Expr_appArg_x21(v___x_437_);
lean_dec_ref(v___x_437_);
v___x_439_ = l_Lean_Expr_appArg_x21(v___x_436_);
lean_dec_ref(v___x_436_);
v___x_440_ = l_Lean_Expr_appArg_x21(v___x_430_);
lean_dec_ref(v___x_430_);
v___x_441_ = l_Lean_Expr_getAppFn_x27(v_expr_429_);
v___x_442_ = l_Lean_Expr_constLevels_x21(v___x_441_);
lean_dec_ref(v___x_441_);
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = l_List_get_x21Internal___redArg(v___x_435_, v___x_442_, v___x_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v___x_438_);
lean_ctor_set(v___x_445_, 2, v___x_439_);
lean_ctor_set(v___x_445_, 3, v___x_440_);
v___x_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
return v___x_446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___boxed(lean_object* v_expr_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f(v_expr_447_);
lean_dec_ref(v_expr_447_);
return v_res_448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg(lean_object* v_e_449_, lean_object* v___y_450_){
_start:
{
uint8_t v___x_452_; 
v___x_452_ = l_Lean_Expr_hasMVar(v_e_449_);
if (v___x_452_ == 0)
{
uint8_t v_tag_453_; 
v_tag_453_ = 0;
struct lean_results_1 _res = {v_e_449_, v_tag_453_};
return _res;
}
else
{
lean_object* v___x_454_; lean_object* v_mctx_455_; lean_object* v___x_456_; lean_object* v_fst_457_; lean_object* v_snd_458_; lean_object* v___x_459_; lean_object* v_cache_460_; lean_object* v_zetaDeltaFVarIds_461_; lean_object* v_postponed_462_; lean_object* v_diag_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_472_; 
v___x_454_ = lean_st_ref_get(v___y_450_);
v_mctx_455_ = lean_ctor_get(v___x_454_, 0);
lean_inc_ref(v_mctx_455_);
lean_dec(v___x_454_);
v___x_456_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_449_, v_mctx_455_);
v_fst_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_fst_457_);
v_snd_458_ = lean_ctor_get(v___x_456_, 1);
lean_inc(v_snd_458_);
lean_dec_ref(v___x_456_);
v___x_459_ = lean_st_ref_take(v___y_450_);
v_cache_460_ = lean_ctor_get(v___x_459_, 1);
v_zetaDeltaFVarIds_461_ = lean_ctor_get(v___x_459_, 2);
v_postponed_462_ = lean_ctor_get(v___x_459_, 3);
v_diag_463_ = lean_ctor_get(v___x_459_, 4);
v_isSharedCheck_472_ = !lean_is_exclusive(v___x_459_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; 
v_unused_473_ = lean_ctor_get(v___x_459_, 0);
lean_dec(v_unused_473_);
v___x_465_ = v___x_459_;
v_isShared_466_ = v_isSharedCheck_472_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_diag_463_);
lean_inc(v_postponed_462_);
lean_inc(v_zetaDeltaFVarIds_461_);
lean_inc(v_cache_460_);
lean_dec(v___x_459_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_472_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_468_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 0, v_snd_458_);
v___x_468_ = v___x_465_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_snd_458_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_cache_460_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_zetaDeltaFVarIds_461_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_postponed_462_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v_diag_463_);
v___x_468_ = v_reuseFailAlloc_471_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
lean_object* v___x_469_; uint8_t v_tag_470_; 
v___x_469_ = lean_st_ref_put(v___y_450_, v___x_468_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_fst_457_, v_tag_470_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg___boxed(lean_object* v_e_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg(v_e_474_, v___y_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v___y_475_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0(lean_object* v_e_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg(v_e_478_, v___y_484_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___boxed(lean_object* v_e_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0(v_e_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
lean_dec_ref(v___y_491_);
return v_res_500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(lean_object* v_msgData_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
lean_object* v___x_507_; lean_object* v_env_508_; uint8_t v___x_509_; lean_object* v_env_510_; lean_object* v___x_511_; lean_object* v_toCold_512_; lean_object* v_mctx_513_; lean_object* v_lctx_514_; lean_object* v_options_515_; lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v_tag_518_; 
v___x_507_ = lean_st_ref_get(v___y_505_);
v_env_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc_ref(v_env_508_);
lean_dec(v___x_507_);
v___x_509_ = 0;
v_env_510_ = l_Lean_Environment_setRecordingDeps(v_env_508_, v___x_509_);
v___x_511_ = lean_st_ref_get(v___y_503_);
v_toCold_512_ = lean_ctor_get(v___y_504_, 0);
v_mctx_513_ = lean_ctor_get(v___x_511_, 0);
lean_inc_ref(v_mctx_513_);
lean_dec(v___x_511_);
v_lctx_514_ = lean_ctor_get(v___y_502_, 2);
v_options_515_ = lean_ctor_get(v_toCold_512_, 2);
lean_inc_ref(v_options_515_);
lean_inc_ref(v_lctx_514_);
v___x_516_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_516_, 0, v_env_510_);
lean_ctor_set(v___x_516_, 1, v_mctx_513_);
lean_ctor_set(v___x_516_, 2, v_lctx_514_);
lean_ctor_set(v___x_516_, 3, v_options_515_);
v___x_517_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v_msgData_501_);
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1___boxed(lean_object* v_msgData_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
lean_object* v_res_525_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(v_msgData_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v___y_523_);
lean_dec_ref(v___y_522_);
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg(lean_object* v_msg_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
lean_object* v_ref_532_; lean_object* v___y_533_; uint8_t v___y_534_; lean_object* v___x_535_; uint8_t v_tag_536_; 
v_ref_532_ = lean_ctor_get(v___y_529_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(v_msg_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
lean_inc(v_ref_532_);
v___x_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_535_, 0, v_ref_532_);
lean_ctor_set(v___x_535_, 1, v___y_533_);
v_tag_536_ = 1;
struct lean_results_1 _res = {v___x_535_, v_tag_536_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg___boxed(lean_object* v_msg_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg(v_msg_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_543_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1(void){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_545_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__0));
v___x_546_ = l_Lean_stringToMessageData(v___x_545_);
return v___x_546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v___y_556_; uint8_t v___y_557_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_548_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
v___y_556_ = _res.v0;
v___y_557_ = _res.v1;
}
if (v___y_557_ == 0)
{
lean_object* v___y_558_; uint8_t v___y_559_; 
lean_inc(v___y_556_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_556_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
lean_object* v___y_560_; uint8_t v___y_561_; lean_object* v___x_562_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__0___redArg(v___y_558_, v_a_552_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
v___x_562_ = l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f(v___y_560_);
lean_dec(v___y_560_);
if (lean_obj_tag(v___x_562_) == 1)
{
lean_object* v_val_563_; lean_object* v___x_564_; uint8_t v_tag_565_; 
v_val_563_ = lean_ctor_get(v___x_562_, 0);
lean_inc(v_val_563_);
lean_dec_ref_known(v___x_562_, 1);
v___x_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_564_, 0, v___y_556_);
lean_ctor_set(v___x_564_, 1, v_val_563_);
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
else
{
lean_object* v___x_566_; 
lean_dec(v___x_562_);
lean_dec(v___y_556_);
v___x_566_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg(v___x_566_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
}
}
else
{
uint8_t v_tag_569_; 
lean_dec(v___y_556_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_558_, v_tag_569_};
return _res;
}
}
else
{
uint8_t v_tag_570_; 
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_556_, v_tag_570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal___boxed(lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(v_a_571_, v_a_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v_a_578_);
lean_dec_ref(v_a_577_);
lean_dec(v_a_576_);
lean_dec_ref(v_a_575_);
lean_dec(v_a_574_);
lean_dec_ref(v_a_573_);
lean_dec(v_a_572_);
lean_dec_ref(v_a_571_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1(lean_object* v_00_u03b1_581_, lean_object* v_msg_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___redArg(v_msg_582_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1___boxed(lean_object* v_00_u03b1_594_, lean_object* v_msg_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_res_605_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1(v_00_u03b1_594_, v_msg_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip(lean_object* v_goal_612_){
_start:
{
lean_object* v_u_613_; lean_object* v_00_u03c3s_614_; lean_object* v_hyps_615_; lean_object* v_target_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_u_613_ = lean_ctor_get(v_goal_612_, 0);
lean_inc(v_u_613_);
v_00_u03c3s_614_ = lean_ctor_get(v_goal_612_, 1);
lean_inc_ref(v_00_u03c3s_614_);
v_hyps_615_ = lean_ctor_get(v_goal_612_, 2);
lean_inc_ref(v_hyps_615_);
v_target_616_ = lean_ctor_get(v_goal_612_, 3);
lean_inc_ref(v_target_616_);
lean_dec_ref(v_goal_612_);
v___x_617_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_strip___closed__1));
v___x_618_ = lean_box(0);
v___x_619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_619_, 0, v_u_613_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
v___x_620_ = l_Lean_mkConst(v___x_617_, v___x_619_);
v___x_621_ = l_Lean_mkApp3(v___x_620_, v_00_u03c3s_614_, v_hyps_615_, v_target_616_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(lean_object* v_goal_622_){
_start:
{
lean_object* v_u_623_; lean_object* v_00_u03c3s_624_; lean_object* v_hyps_625_; lean_object* v_target_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_u_623_ = lean_ctor_get(v_goal_622_, 0);
lean_inc(v_u_623_);
v_00_u03c3s_624_ = lean_ctor_get(v_goal_622_, 1);
lean_inc_ref(v_00_u03c3s_624_);
v_hyps_625_ = lean_ctor_get(v_goal_622_, 2);
lean_inc_ref(v_hyps_625_);
v_target_626_ = lean_ctor_get(v_goal_622_, 3);
lean_inc_ref(v_target_626_);
lean_dec_ref(v_goal_622_);
v___x_627_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__2));
v___x_628_ = lean_box(0);
v___x_629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_629_, 0, v_u_623_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
v___x_630_ = l_Lean_mkConst(v___x_627_, v___x_629_);
v___x_631_ = l_Lean_mkApp3(v___x_630_, v_00_u03c3s_624_, v_hyps_625_, v_target_626_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go_spec__0(lean_object* v_msg_632_){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_box(0);
v___x_634_ = lean_panic_fn_borrowed(v___x_633_, v_msg_632_);
return v___x_634_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_638_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__2));
v___x_639_ = lean_unsigned_to_nat(8u);
v___x_640_ = lean_unsigned_to_nat(141u);
v___x_641_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__1));
v___x_642_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__0));
v___x_643_ = l_mkPanicMessageWithDecl(v___x_642_, v___x_641_, v___x_640_, v___x_639_, v___x_638_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go(lean_object* v_name_644_, lean_object* v_e_645_, lean_object* v_p_646_){
_start:
{
lean_object* v___x_647_; 
lean_inc_ref(v_e_645_);
v___x_647_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_e_645_);
if (lean_obj_tag(v___x_647_) == 1)
{
lean_object* v_val_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_659_; 
lean_dec_ref(v_e_645_);
v_val_648_ = lean_ctor_get(v___x_647_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_659_ == 0)
{
v___x_650_ = v___x_647_;
v_isShared_651_ = v_isSharedCheck_659_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_val_648_);
lean_dec(v___x_647_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_659_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v_name_652_; uint8_t v___x_653_; 
v_name_652_ = lean_ctor_get(v_val_648_, 0);
v___x_653_ = lean_name_eq(v_name_652_, v_name_644_);
if (v___x_653_ == 0)
{
lean_object* v___x_654_; 
lean_del_object(v___x_650_);
lean_dec(v_val_648_);
lean_dec(v_p_646_);
v___x_654_ = lean_box(0);
return v___x_654_;
}
else
{
lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_655_, 0, v_p_646_);
lean_ctor_set(v___x_655_, 1, v_val_648_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_655_);
v___x_657_ = v___x_650_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
else
{
lean_object* v___x_660_; 
lean_dec(v___x_647_);
v___x_660_ = l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(v_e_645_);
if (lean_obj_tag(v___x_660_) == 1)
{
lean_object* v_val_661_; lean_object* v_snd_662_; lean_object* v_snd_663_; lean_object* v_fst_664_; lean_object* v_snd_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
lean_dec_ref(v_e_645_);
v_val_661_ = lean_ctor_get(v___x_660_, 0);
lean_inc(v_val_661_);
lean_dec_ref_known(v___x_660_, 1);
v_snd_662_ = lean_ctor_get(v_val_661_, 1);
lean_inc(v_snd_662_);
lean_dec(v_val_661_);
v_snd_663_ = lean_ctor_get(v_snd_662_, 1);
lean_inc(v_snd_663_);
lean_dec(v_snd_662_);
v_fst_664_ = lean_ctor_get(v_snd_663_, 0);
lean_inc(v_fst_664_);
v_snd_665_ = lean_ctor_get(v_snd_663_, 1);
lean_inc(v_snd_665_);
lean_dec(v_snd_663_);
v___x_666_ = l_Lean_Elab_Tactic_Do_ProofMode_pushLeftConjunct(v_p_646_);
v___x_667_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go(v_name_644_, v_snd_665_, v___x_666_);
if (!lean_is_scalar(v___x_667_))
{
lean_dec(v_fst_664_);
lean_dec(v_p_646_);
return v___x_667_;
}
else
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_Elab_Tactic_Do_ProofMode_pushRightConjunct(v_p_646_);
lean_dec(v_p_646_);
v_e_645_ = v_fst_664_;
v_p_646_ = v___x_668_;
goto _start;
}
}
else
{
lean_object* v___x_670_; 
lean_dec(v___x_660_);
lean_dec(v_p_646_);
v___x_670_ = l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(v_e_645_);
if (lean_obj_tag(v___x_670_) == 1)
{
lean_object* v___x_671_; 
lean_dec_ref_known(v___x_670_, 1);
v___x_671_ = lean_box(0);
return v___x_671_;
}
else
{
lean_object* v___x_672_; lean_object* v___x_673_; 
lean_dec(v___x_670_);
v___x_672_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3, &l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3_once, _init_l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___closed__3);
v___x_673_ = l_panic___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go_spec__0(v___x_672_);
return v___x_673_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go___boxed(lean_object* v_name_674_, lean_object* v_e_675_, lean_object* v_p_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go(v_name_674_, v_e_675_, v_p_676_);
lean_dec(v_name_674_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f(lean_object* v_goal_678_, lean_object* v_name_679_){
_start:
{
lean_object* v_hyps_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v_hyps_680_ = lean_ctor_get(v_goal_678_, 2);
lean_inc_ref(v_hyps_680_);
lean_dec_ref(v_goal_678_);
v___x_681_ = l_Lean_SubExpr_Pos_root;
v___x_682_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f_go(v_name_679_, v_hyps_680_, v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f___boxed(lean_object* v_goal_683_, lean_object* v_name_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_findHyp_x3f(v_goal_683_, v_name_684_);
lean_dec(v_name_684_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(lean_object* v_msg_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v_ref_692_; lean_object* v___y_693_; uint8_t v___y_694_; lean_object* v___x_695_; uint8_t v_tag_696_; 
v_ref_692_ = lean_ctor_get(v___y_689_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(v_msg_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
lean_inc(v_ref_692_);
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v_ref_692_);
lean_ctor_set(v___x_695_, 1, v___y_693_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg___boxed(lean_object* v_msg_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v_res_703_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(v_msg_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
return v_res_703_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_711_, lean_object* v_x_712_){
_start:
{
if (lean_obj_tag(v_x_712_) == 1)
{
lean_object* v_pre_713_; 
v_pre_713_ = lean_ctor_get(v_x_712_, 0);
switch(lean_obj_tag(v_pre_713_))
{
case 1:
{
lean_object* v_pre_714_; 
v_pre_714_ = lean_ctor_get(v_pre_713_, 0);
switch(lean_obj_tag(v_pre_714_))
{
case 0:
{
lean_object* v_str_715_; lean_object* v_str_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_str_715_ = lean_ctor_get(v_x_712_, 1);
v_str_716_ = lean_ctor_get(v_pre_713_, 1);
v___x_717_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_718_ = lean_string_dec_eq(v_str_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; uint8_t v___x_720_; 
v___x_719_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_parseMGoal_x3f___closed__0));
v___x_720_ = lean_string_dec_eq(v_str_716_, v___x_719_);
if (v___x_720_ == 0)
{
return v___x_720_;
}
else
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_722_ = lean_string_dec_eq(v_str_715_, v___x_721_);
if (v___x_722_ == 0)
{
return v___x_722_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
else
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_724_ = lean_string_dec_eq(v_str_715_, v___x_723_);
if (v___x_724_ == 0)
{
return v___x_724_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
case 1:
{
lean_object* v_pre_725_; 
v_pre_725_ = lean_ctor_get(v_pre_714_, 0);
if (lean_obj_tag(v_pre_725_) == 0)
{
lean_object* v_str_726_; lean_object* v_str_727_; lean_object* v_str_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v_str_726_ = lean_ctor_get(v_x_712_, 1);
v_str_727_ = lean_ctor_get(v_pre_713_, 1);
v_str_728_ = lean_ctor_get(v_pre_714_, 1);
v___x_729_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_730_ = lean_string_dec_eq(v_str_728_, v___x_729_);
if (v___x_730_ == 0)
{
return v___x_730_;
}
else
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_732_ = lean_string_dec_eq(v_str_727_, v___x_731_);
if (v___x_732_ == 0)
{
return v___x_732_;
}
else
{
lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_733_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_734_ = lean_string_dec_eq(v_str_726_, v___x_733_);
if (v___x_734_ == 0)
{
return v___x_734_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
}
else
{
uint8_t v___x_735_; 
v___x_735_ = 0;
return v___x_735_;
}
}
default: 
{
uint8_t v___x_736_; 
v___x_736_ = 0;
return v___x_736_;
}
}
}
case 0:
{
lean_object* v_str_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v_str_737_ = lean_ctor_get(v_x_712_, 1);
v___x_738_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_739_ = lean_string_dec_eq(v_str_737_, v___x_738_);
if (v___x_739_ == 0)
{
return v___x_739_;
}
else
{
return v_suppressElabErrors_711_;
}
}
default: 
{
uint8_t v___x_740_; 
v___x_740_ = 0;
return v___x_740_;
}
}
}
else
{
uint8_t v___x_741_; 
v___x_741_ = 0;
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_742_, lean_object* v_x_743_){
_start:
{
uint8_t v_suppressElabErrors_boxed_744_; uint8_t v_res_745_; lean_object* v_r_746_; 
v_suppressElabErrors_boxed_744_ = lean_unbox(v_suppressElabErrors_742_);
v_res_745_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_744_, v_x_743_);
lean_dec(v_x_743_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3(lean_object* v_opts_747_, lean_object* v_opt_748_){
_start:
{
lean_object* v_name_749_; lean_object* v_defValue_750_; lean_object* v_map_751_; lean_object* v___x_752_; 
v_name_749_ = lean_ctor_get(v_opt_748_, 0);
v_defValue_750_ = lean_ctor_get(v_opt_748_, 1);
v_map_751_ = lean_ctor_get(v_opts_747_, 0);
v___x_752_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_751_, v_name_749_);
if (!lean_is_scalar(v___x_752_))
{
lean_object* v_val_754_; 
v_val_754_ = lean_ctor_get(v___x_752_, 0);
lean_inc(v_val_754_);
lean_dec_ref_known(v___x_752_, 1);
if (lean_obj_tag(v_val_754_) == 1)
{
uint8_t v_v_755_; 
v_v_755_ = lean_ctor_get_uint8(v_val_754_, 0);
lean_dec_ref_known(v_val_754_, 0);
return v_v_755_;
}
else
{
uint8_t v___x_756_; 
lean_dec(v_val_754_);
v___x_756_ = lean_unbox(v_defValue_750_);
return v___x_756_;
}
}
else
{
uint8_t v___x_753_; 
v___x_753_ = lean_unbox(v_defValue_750_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_757_, lean_object* v_opt_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3(v_opts_757_, v_opt_758_);
lean_dec_ref(v_opt_758_);
lean_dec_ref(v_opts_757_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1(lean_object* v_ref_762_, lean_object* v_msgData_763_, uint8_t v_severity_764_, uint8_t v_isSilent_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
uint8_t v___y_772_; lean_object* v___y_773_; uint8_t v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v_toCold_779_; lean_object* v___y_780_; lean_object* v___y_809_; lean_object* v___y_810_; uint8_t v___y_811_; lean_object* v___y_812_; uint8_t v___y_813_; uint8_t v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_830_; uint8_t v___y_831_; lean_object* v___y_832_; uint8_t v___y_833_; uint8_t v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; uint8_t v___y_840_; uint8_t v___y_841_; uint8_t v___x_851_; uint8_t v___y_853_; uint8_t v___x_859_; 
v___x_851_ = 2;
v___x_859_ = l_Lean_instBEqMessageSeverity_beq(v_severity_764_, v___x_851_);
if (v___x_859_ == 0)
{
v___y_853_ = v___x_859_;
goto v___jp_852_;
}
else
{
uint8_t v___x_860_; 
lean_inc_ref(v_msgData_763_);
v___x_860_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_763_);
if (v___x_860_ == 0)
{
v___y_853_ = v___x_860_;
goto v___jp_852_;
}
else
{
lean_object* v___x_861_; uint8_t v_tag_862_; 
lean_dec_ref(v_msgData_763_);
v___x_861_ = lean_box(0);
v_tag_862_ = 0;
struct lean_results_1 _res = {v___x_861_, v_tag_862_};
return _res;
}
}
v___jp_771_:
{
lean_object* v_currNamespace_781_; lean_object* v_openDecls_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v_env_787_; lean_object* v_nextMacroScope_788_; lean_object* v_ngen_789_; lean_object* v_auxDeclNGen_790_; lean_object* v_traceState_791_; lean_object* v_cache_792_; lean_object* v_recordedDeps_793_; lean_object* v_messages_794_; lean_object* v_infoState_795_; lean_object* v_snapshotTasks_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_807_; 
v_currNamespace_781_ = lean_ctor_get(v_toCold_779_, 4);
v_openDecls_782_ = lean_ctor_get(v_toCold_779_, 5);
lean_inc(v_openDecls_782_);
lean_inc(v_currNamespace_781_);
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v_currNamespace_781_);
lean_ctor_set(v___x_783_, 1, v_openDecls_782_);
v___x_784_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v___y_777_);
lean_inc_ref(v___y_773_);
lean_inc_ref(v___y_775_);
v___x_785_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_785_, 0, v___y_775_);
lean_ctor_set(v___x_785_, 1, v___y_778_);
lean_ctor_set(v___x_785_, 2, v___y_776_);
lean_ctor_set(v___x_785_, 3, v___y_773_);
lean_ctor_set(v___x_785_, 4, v___x_784_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*5, v___y_774_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*5 + 1, v___y_772_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*5 + 2, v_isSilent_765_);
v___x_786_ = lean_st_ref_take(v___y_780_);
v_env_787_ = lean_ctor_get(v___x_786_, 0);
v_nextMacroScope_788_ = lean_ctor_get(v___x_786_, 1);
v_ngen_789_ = lean_ctor_get(v___x_786_, 2);
v_auxDeclNGen_790_ = lean_ctor_get(v___x_786_, 3);
v_traceState_791_ = lean_ctor_get(v___x_786_, 4);
v_cache_792_ = lean_ctor_get(v___x_786_, 5);
v_recordedDeps_793_ = lean_ctor_get(v___x_786_, 6);
v_messages_794_ = lean_ctor_get(v___x_786_, 7);
v_infoState_795_ = lean_ctor_get(v___x_786_, 8);
v_snapshotTasks_796_ = lean_ctor_get(v___x_786_, 9);
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_786_);
if (v_isSharedCheck_807_ == 0)
{
v___x_798_ = v___x_786_;
v_isShared_799_ = v_isSharedCheck_807_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_snapshotTasks_796_);
lean_inc(v_infoState_795_);
lean_inc(v_messages_794_);
lean_inc(v_recordedDeps_793_);
lean_inc(v_cache_792_);
lean_inc(v_traceState_791_);
lean_inc(v_auxDeclNGen_790_);
lean_inc(v_ngen_789_);
lean_inc(v_nextMacroScope_788_);
lean_inc(v_env_787_);
lean_dec(v___x_786_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_807_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_800_ = lean_box(0);
v___x_801_ = l_Lean_MessageLog_add(v___x_785_, v_messages_794_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 7, v___x_801_);
v___x_803_ = v___x_798_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_env_787_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_nextMacroScope_788_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_ngen_789_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v_auxDeclNGen_790_);
lean_ctor_set(v_reuseFailAlloc_806_, 4, v_traceState_791_);
lean_ctor_set(v_reuseFailAlloc_806_, 5, v_cache_792_);
lean_ctor_set(v_reuseFailAlloc_806_, 6, v_recordedDeps_793_);
lean_ctor_set(v_reuseFailAlloc_806_, 7, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_806_, 8, v_infoState_795_);
lean_ctor_set(v_reuseFailAlloc_806_, 9, v_snapshotTasks_796_);
v___x_803_ = v_reuseFailAlloc_806_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_object* v___x_804_; uint8_t v_tag_805_; 
v___x_804_ = lean_st_ref_put(v___y_780_, v___x_803_);
v_tag_805_ = 0;
struct lean_results_1 _res = {v___x_800_, v_tag_805_};
return _res;
}
}
}
v___jp_808_:
{
lean_object* v_fileName_817_; lean_object* v_fileMap_818_; lean_object* v___x_819_; lean_object* v___y_820_; uint8_t v___y_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v_fileName_817_ = lean_ctor_get(v___y_812_, 0);
v_fileMap_818_ = lean_ctor_get(v___y_812_, 1);
v___x_819_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_763_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_ensureMGoal_spec__1_spec__1(v___x_819_, v___y_766_, v___y_767_, v___y_768_, v___y_769_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_818_, 2);
v___x_822_ = l_Lean_FileMap_toPosition(v_fileMap_818_, v___y_815_);
lean_dec(v___y_815_);
v___x_823_ = l_Lean_FileMap_toPosition(v_fileMap_818_, v___y_816_);
lean_dec(v___y_816_);
v___x_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
v___x_825_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___closed__0));
if (v___y_814_ == 0)
{
lean_dec_ref(v___y_810_);
v___y_772_ = v___y_811_;
v___y_773_ = v___x_825_;
v___y_774_ = v___y_813_;
v___y_775_ = v_fileName_817_;
v___y_776_ = v___x_824_;
v___y_777_ = v___y_820_;
v___y_778_ = v___x_822_;
v_toCold_779_ = v___y_809_;
v___y_780_ = v___y_769_;
goto v___jp_771_;
}
else
{
uint8_t v___x_826_; 
lean_inc(v___y_820_);
v___x_826_ = l_Lean_MessageData_hasTag(v___y_810_, v___y_820_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; uint8_t v_tag_828_; 
lean_dec_ref_known(v___x_824_, 1);
lean_dec_ref(v___x_822_);
lean_dec(v___y_820_);
v___x_827_ = lean_box(0);
v_tag_828_ = 0;
struct lean_results_1 _res = {v___x_827_, v_tag_828_};
return _res;
}
else
{
v___y_772_ = v___y_811_;
v___y_773_ = v___x_825_;
v___y_774_ = v___y_813_;
v___y_775_ = v_fileName_817_;
v___y_776_ = v___x_824_;
v___y_777_ = v___y_820_;
v___y_778_ = v___x_822_;
v_toCold_779_ = v___y_809_;
v___y_780_ = v___y_769_;
goto v___jp_771_;
}
}
}
v___jp_829_:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_Syntax_getTailPos_x3f(v___y_835_, v___y_834_);
lean_dec(v___y_835_);
if (!lean_is_scalar(v___x_837_))
{
lean_object* v_val_838_; 
v_val_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_val_838_);
lean_dec_ref_known(v___x_837_, 1);
v___y_809_ = v___y_830_;
v___y_810_ = v___y_832_;
v___y_811_ = v___y_833_;
v___y_812_ = v___y_830_;
v___y_813_ = v___y_834_;
v___y_814_ = v___y_831_;
v___y_815_ = v___y_836_;
v___y_816_ = v_val_838_;
goto v___jp_808_;
}
else
{
lean_inc(v___y_836_);
v___y_809_ = v___y_830_;
v___y_810_ = v___y_832_;
v___y_811_ = v___y_833_;
v___y_812_ = v___y_830_;
v___y_813_ = v___y_834_;
v___y_814_ = v___y_831_;
v___y_815_ = v___y_836_;
v___y_816_ = v___y_836_;
goto v___jp_808_;
}
}
v___jp_839_:
{
lean_object* v_toCold_842_; lean_object* v_ref_843_; uint8_t v_suppressElabErrors_844_; lean_object* v___x_845_; lean_object* v___f_846_; lean_object* v_ref_847_; lean_object* v___x_848_; 
v_toCold_842_ = lean_ctor_get(v___y_768_, 0);
v_ref_843_ = lean_ctor_get(v___y_768_, 2);
v_suppressElabErrors_844_ = lean_ctor_get_uint8(v___y_768_, sizeof(void*)*3 + 2);
v___x_845_ = lean_box(v_suppressElabErrors_844_);
v___f_846_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_846_, 0, v___x_845_);
v_ref_847_ = l_Lean_replaceRef(v_ref_762_, v_ref_843_);
v___x_848_ = l_Lean_Syntax_getPos_x3f(v_ref_847_, v___y_840_);
if (!lean_is_scalar(v___x_848_))
{
lean_object* v_val_850_; 
v_val_850_ = lean_ctor_get(v___x_848_, 0);
lean_inc(v_val_850_);
lean_dec_ref_known(v___x_848_, 1);
v___y_830_ = v_toCold_842_;
v___y_831_ = v_suppressElabErrors_844_;
v___y_832_ = v___f_846_;
v___y_833_ = v___y_841_;
v___y_834_ = v___y_840_;
v___y_835_ = v_ref_847_;
v___y_836_ = v_val_850_;
goto v___jp_829_;
}
else
{
lean_object* v___x_849_; 
v___x_849_ = lean_unsigned_to_nat(0u);
v___y_830_ = v_toCold_842_;
v___y_831_ = v_suppressElabErrors_844_;
v___y_832_ = v___f_846_;
v___y_833_ = v___y_841_;
v___y_834_ = v___y_840_;
v___y_835_ = v_ref_847_;
v___y_836_ = v___x_849_;
goto v___jp_829_;
}
}
v___jp_852_:
{
uint8_t v___x_854_; uint8_t v___x_855_; 
v___x_854_ = 1;
v___x_855_ = l_Lean_instBEqMessageSeverity_beq(v_severity_764_, v___x_854_);
if (v___x_855_ == 0)
{
v___y_840_ = v___y_853_;
v___y_841_ = v_severity_764_;
goto v___jp_839_;
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v___x_856_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_768_);
v___x_857_ = l_Lean_warningAsError;
v___x_858_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1_spec__3(v___x_856_, v___x_857_);
lean_dec_ref(v___x_856_);
if (v___x_858_ == 0)
{
v___y_840_ = v___y_853_;
v___y_841_ = v_severity_764_;
goto v___jp_839_;
}
else
{
v___y_840_ = v___y_853_;
v___y_841_ = v___x_851_;
goto v___jp_839_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_863_, lean_object* v_msgData_864_, lean_object* v_severity_865_, lean_object* v_isSilent_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
uint8_t v_severity_boxed_872_; uint8_t v_isSilent_boxed_873_; lean_object* v_res_874_; 
v_severity_boxed_872_ = lean_unbox(v_severity_865_);
v_isSilent_boxed_873_ = lean_unbox(v_isSilent_866_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1(v_ref_863_, v_msgData_864_, v_severity_boxed_872_, v_isSilent_boxed_873_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v_res_874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_874_, 0, _res.v0);
}
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v_ref_863_);
return v_res_874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0(lean_object* v_msgData_875_, uint8_t v_severity_876_, uint8_t v_isSilent_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v_ref_883_; 
v_ref_883_ = lean_ctor_get(v___y_880_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0_spec__1(v_ref_883_, v_msgData_875_, v_severity_876_, v_isSilent_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0___boxed(lean_object* v_msgData_886_, lean_object* v_severity_887_, lean_object* v_isSilent_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
uint8_t v_severity_boxed_894_; uint8_t v_isSilent_boxed_895_; lean_object* v_res_896_; 
v_severity_boxed_894_ = lean_unbox(v_severity_887_);
v_isSilent_boxed_895_ = lean_unbox(v_isSilent_888_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0(v_msgData_886_, v_severity_boxed_894_, v_isSilent_boxed_895_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
return v_res_896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0(lean_object* v_msgData_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
uint8_t v___x_903_; uint8_t v___x_904_; 
v___x_903_ = 1;
v___x_904_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0_spec__0(v_msgData_897_, v___x_903_, v___x_904_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0___boxed(lean_object* v_msgData_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0(v_msgData_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
return v_res_913_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__0));
v___x_916_ = l_Lean_stringToMessageData(v___x_915_);
return v___x_916_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3(void){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__2));
v___x_919_ = l_Lean_stringToMessageData(v___x_918_);
return v___x_919_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_921_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__4));
v___x_922_ = l_Lean_stringToMessageData(v___x_921_);
return v___x_922_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7(void){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__6));
v___x_925_ = l_Lean_stringToMessageData(v___x_924_);
return v___x_925_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__8));
v___x_928_ = l_Lean_stringToMessageData(v___x_927_);
return v___x_928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_checkHasType(lean_object* v_expr_929_, lean_object* v_expectedType_930_, uint8_t v_suppressWarning_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; uint8_t v___x_953_; lean_object* v___y_954_; uint8_t v___y_955_; 
v___x_953_ = 0;
lean_inc_ref(v_expr_929_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v_expr_929_, v___x_953_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
lean_object* v___y_956_; uint8_t v___y_957_; 
lean_dec(v___y_954_);
lean_inc_ref(v_expectedType_930_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v_expectedType_930_, v___x_953_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
if (v___y_957_ == 0)
{
lean_object* v___x_958_; 
lean_dec(v___y_956_);
lean_inc_ref(v_expr_929_);
v___x_958_ = lean_infer_type(v_expr_929_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
if (lean_ptr_tag(v___x_958_) == 0)
{
lean_object* v_a_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v_a_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc_n(v_a_959_, 2);
lean_dec_ref_known(v___x_958_, 1);
lean_inc_ref(v_expectedType_930_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_a_959_, v_expectedType_930_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
uint8_t v___x_962_; 
v___x_962_ = lean_unbox(v___y_960_);
lean_dec(v___y_960_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_963_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5, &l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__5);
v___x_964_ = l_Lean_indentExpr(v_expr_929_);
v___x_965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_963_);
lean_ctor_set(v___x_965_, 1, v___x_964_);
v___x_966_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7, &l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__7);
v___x_967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_965_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v___x_968_ = l_Lean_indentExpr(v_a_959_);
v___x_969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_967_);
lean_ctor_set(v___x_969_, 1, v___x_968_);
v___x_970_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9, &l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__9);
v___x_971_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_971_, 0, v___x_969_);
lean_ctor_set(v___x_971_, 1, v___x_970_);
v___x_972_ = l_Lean_indentExpr(v_expectedType_930_);
v___x_973_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_971_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(v___x_973_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
}
else
{
lean_dec(v_a_959_);
v___y_938_ = v_a_932_;
v___y_939_ = v_a_933_;
v___y_940_ = v_a_934_;
v___y_941_ = v_a_935_;
goto v___jp_937_;
}
}
else
{
uint8_t v_tag_976_; 
lean_dec(v_a_959_);
lean_dec_ref(v_expectedType_930_);
lean_dec_ref(v_expr_929_);
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_976_};
return _res;
}
}
else
{
lean_object* v_a_977_; uint8_t v_tag_978_; 
lean_dec_ref(v_expectedType_930_);
lean_dec_ref(v_expr_929_);
v_a_977_ = lean_ctor_get(v___x_958_, 0);
lean_inc(v_a_977_);
lean_dec_ref_known(v___x_958_, 1);
v_tag_978_ = 1;
struct lean_results_1 _res = {v_a_977_, v_tag_978_};
return _res;
}
}
else
{
lean_dec_ref(v_expectedType_930_);
lean_dec_ref(v_expr_929_);
struct lean_results_1 _res = {v___y_956_, v___y_957_};
return _res;
}
}
else
{
lean_dec_ref(v_expectedType_930_);
lean_dec_ref(v_expr_929_);
struct lean_results_1 _res = {v___y_954_, v___y_955_};
return _res;
}
v___jp_937_:
{
if (v_suppressWarning_931_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_942_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__1);
v___x_943_ = l_Lean_MessageData_ofExpr(v_expr_929_);
v___x_944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_942_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
v___x_945_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___closed__3);
v___x_946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_944_);
lean_ctor_set(v___x_946_, 1, v___x_945_);
v___x_947_ = l_Lean_MessageData_ofExpr(v_expectedType_930_);
v___x_948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_946_);
lean_ctor_set(v___x_948_, 1, v___x_947_);
return l_Lean_logWarning___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__0(v___x_948_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
}
else
{
lean_object* v___x_951_; uint8_t v_tag_952_; 
lean_dec_ref(v_expectedType_930_);
lean_dec_ref(v_expr_929_);
v___x_951_ = lean_box(0);
v_tag_952_ = 0;
struct lean_results_1 _res = {v___x_951_, v_tag_952_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_checkHasType___boxed(lean_object* v_expr_979_, lean_object* v_expectedType_980_, lean_object* v_suppressWarning_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
uint8_t v_suppressWarning_boxed_987_; lean_object* v_res_988_; 
v_suppressWarning_boxed_987_ = lean_unbox(v_suppressWarning_981_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_checkHasType(v_expr_979_, v_expectedType_980_, v_suppressWarning_boxed_987_, v_a_982_, v_a_983_, v_a_984_, v_a_985_);
v_res_988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_988_, 0, _res.v0);
}
lean_dec(v_a_985_);
lean_dec_ref(v_a_984_);
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
return v_res_988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1(lean_object* v_00_u03b1_989_, lean_object* v_msg_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(v_msg_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___boxed(lean_object* v_00_u03b1_998_, lean_object* v_msg_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
lean_object* v_res_1005_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1(v_00_u03b1_998_, v_msg_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_);
v_res_1005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1005_, 0, _res.v0);
}
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
return v_res_1005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_checkProof(lean_object* v_goal_1006_, lean_object* v_prf_1007_, uint8_t v_suppressWarning_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v_goal_1006_);
return l_Lean_Elab_Tactic_Do_ProofMode_checkHasType(v_prf_1007_, v___x_1014_, v_suppressWarning_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_checkProof___boxed(lean_object* v_goal_1017_, lean_object* v_prf_1018_, lean_object* v_suppressWarning_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
uint8_t v_suppressWarning_boxed_1025_; lean_object* v_res_1026_; 
v_suppressWarning_boxed_1025_ = lean_unbox(v_suppressWarning_1019_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_checkProof(v_goal_1017_, v_prf_1018_, v_suppressWarning_boxed_1025_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v_res_1026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1026_, 0, _res.v0);
}
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
return v_res_1026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(lean_object* v_x_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v___x_1042_; uint8_t v___x_1043_; 
v___x_1042_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2));
lean_inc(v_x_1038_);
v___x_1043_ = l_Lean_Syntax_isOfKind(v_x_1038_, v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
v___x_1044_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1044_, v_a_1039_, v_a_1040_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
lean_object* v___x_1047_; uint8_t v_tag_1048_; 
v___x_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___y_1045_);
lean_ctor_set(v___x_1047_, 1, v_x_1038_);
v_tag_1048_ = 0;
struct lean_results_1 _res = {v___x_1047_, v_tag_1048_};
return _res;
}
else
{
uint8_t v_tag_1049_; 
lean_dec(v_x_1038_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1049_};
return _res;
}
}
else
{
lean_object* v___x_1050_; lean_object* v_name_1051_; lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1050_ = lean_unsigned_to_nat(0u);
v_name_1051_ = l_Lean_Syntax_getArg(v_x_1038_, v___x_1050_);
v___x_1052_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__6));
lean_inc(v_name_1051_);
v___x_1053_ = l_Lean_Syntax_isOfKind(v_name_1051_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; 
lean_dec(v_name_1051_);
v___x_1054_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1054_, v_a_1039_, v_a_1040_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
if (v___y_1056_ == 0)
{
lean_object* v___x_1057_; uint8_t v_tag_1058_; 
v___x_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1057_, 0, v___y_1055_);
lean_ctor_set(v___x_1057_, 1, v_x_1038_);
v_tag_1058_ = 0;
struct lean_results_1 _res = {v___x_1057_, v_tag_1058_};
return _res;
}
else
{
uint8_t v_tag_1059_; 
lean_dec(v_x_1038_);
v_tag_1059_ = 1;
struct lean_results_1 _res = {v___y_1055_, v_tag_1059_};
return _res;
}
}
else
{
lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v_tag_1062_; 
lean_dec(v_x_1038_);
v___x_1060_ = l_Lean_TSyntax_getId(v_name_1051_);
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v_name_1051_);
v_tag_1062_ = 0;
struct lean_results_1 _res = {v___x_1061_, v_tag_1062_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___boxed(lean_object* v_x_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(v_x_1063_, v_a_1064_, v_a_1065_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0(lean_object* v_as_1068_, size_t v_i_1069_, size_t v_stop_1070_, lean_object* v_b_1071_){
_start:
{
uint8_t v___x_1072_; 
v___x_1072_ = lean_usize_dec_eq(v_i_1069_, v_stop_1070_);
if (v___x_1072_ == 0)
{
size_t v___x_1073_; size_t v___x_1074_; lean_object* v___x_1075_; lean_object* v_snd_1076_; lean_object* v_fst_1077_; lean_object* v_fst_1078_; lean_object* v_snd_1079_; uint8_t v___x_1080_; lean_object* v___x_1081_; 
v___x_1073_ = ((size_t)1ULL);
v___x_1074_ = lean_usize_sub(v_i_1069_, v___x_1073_);
v___x_1075_ = lean_array_uget_borrowed(v_as_1068_, v___x_1074_);
v_snd_1076_ = lean_ctor_get(v___x_1075_, 1);
v_fst_1077_ = lean_ctor_get(v___x_1075_, 0);
v_fst_1078_ = lean_ctor_get(v_snd_1076_, 0);
v_snd_1079_ = lean_ctor_get(v_snd_1076_, 1);
v___x_1080_ = lean_unbox(v_snd_1079_);
lean_inc(v_fst_1078_);
lean_inc(v_fst_1077_);
v___x_1081_ = l_Lean_Expr_lam___override(v_fst_1077_, v_fst_1078_, v_b_1071_, v___x_1080_);
v_i_1069_ = v___x_1074_;
v_b_1071_ = v___x_1081_;
goto _start;
}
else
{
return v_b_1071_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0___boxed(lean_object* v_as_1083_, lean_object* v_i_1084_, lean_object* v_stop_1085_, lean_object* v_b_1086_){
_start:
{
size_t v_i_boxed_1087_; size_t v_stop_boxed_1088_; lean_object* v_res_1089_; 
v_i_boxed_1087_ = lean_unbox_usize(v_i_1084_);
lean_dec(v_i_1084_);
v_stop_boxed_1088_ = lean_unbox_usize(v_stop_1085_);
lean_dec(v_stop_1085_);
v_res_1089_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0(v_as_1083_, v_i_boxed_1087_, v_stop_boxed_1088_, v_b_1086_);
lean_dec_ref(v_as_1083_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap(lean_object* v_revLams_1090_, lean_object* v_revAppArgs_1091_, lean_object* v_body_1092_){
_start:
{
uint8_t v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1093_ = 0;
v___x_1094_ = l_Lean_Expr_betaRev(v_body_1092_, v_revAppArgs_1091_, v___x_1093_, v___x_1093_);
v___x_1095_ = lean_array_get_size(v_revLams_1090_);
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1097_ = lean_nat_dec_lt(v___x_1096_, v___x_1095_);
if (v___x_1097_ == 0)
{
return v___x_1094_;
}
else
{
size_t v___x_1098_; size_t v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = lean_usize_of_nat(v___x_1095_);
v___x_1099_ = ((size_t)0ULL);
v___x_1100_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap_spec__0(v_revLams_1090_, v___x_1098_, v___x_1099_, v___x_1094_);
return v___x_1100_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap___boxed(lean_object* v_revLams_1101_, lean_object* v_revAppArgs_1102_, lean_object* v_body_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap(v_revLams_1101_, v_revAppArgs_1102_, v_body_1103_);
lean_dec_ref(v_revAppArgs_1102_);
lean_dec_ref(v_revLams_1101_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_go(lean_object* v_00_u03c3s_1105_, lean_object* v_revLams_1106_, lean_object* v_revAppArgs_1107_, lean_object* v_e_1108_){
_start:
{
lean_object* v___x_1109_; 
lean_inc_ref(v_e_1108_);
v___x_1109_ = l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(v_e_1108_);
if (lean_obj_tag(v___x_1109_) == 1)
{
lean_object* v_val_1110_; lean_object* v_fst_1111_; lean_object* v___x_1112_; 
lean_dec_ref(v_e_1108_);
lean_dec_ref(v_revAppArgs_1107_);
lean_dec_ref(v_revLams_1106_);
v_val_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc(v_val_1110_);
lean_dec_ref_known(v___x_1109_, 1);
v_fst_1111_ = lean_ctor_get(v_val_1110_, 0);
lean_inc(v_fst_1111_);
lean_dec(v_val_1110_);
v___x_1112_ = l_Lean_Elab_Tactic_Do_ProofMode_emptyHyp(v_fst_1111_, v_00_u03c3s_1105_);
return v___x_1112_;
}
else
{
lean_object* v___x_1113_; 
lean_dec(v___x_1109_);
lean_inc_ref(v_e_1108_);
v___x_1113_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_e_1108_);
if (lean_obj_tag(v___x_1113_) == 1)
{
lean_object* v_val_1114_; lean_object* v_name_1115_; lean_object* v_uniq_1116_; lean_object* v_p_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1126_; 
lean_dec_ref(v_e_1108_);
lean_dec_ref(v_00_u03c3s_1105_);
v_val_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_val_1114_);
lean_dec_ref_known(v___x_1113_, 1);
v_name_1115_ = lean_ctor_get(v_val_1114_, 0);
v_uniq_1116_ = lean_ctor_get(v_val_1114_, 1);
v_p_1117_ = lean_ctor_get(v_val_1114_, 2);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_val_1114_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1119_ = v_val_1114_;
v_isShared_1120_ = v_isSharedCheck_1126_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_p_1117_);
lean_inc(v_uniq_1116_);
lean_inc(v_name_1115_);
lean_dec(v_val_1114_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1126_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; lean_object* v___x_1123_; 
v___x_1121_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap(v_revLams_1106_, v_revAppArgs_1107_, v_p_1117_);
lean_dec_ref(v_revAppArgs_1107_);
lean_dec_ref(v_revLams_1106_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 2, v___x_1121_);
v___x_1123_ = v___x_1119_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_name_1115_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_uniq_1116_);
lean_ctor_set(v_reuseFailAlloc_1125_, 2, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; 
v___x_1124_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_1123_);
return v___x_1124_;
}
}
}
else
{
lean_object* v___x_1127_; 
lean_dec(v___x_1113_);
v___x_1127_ = l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(v_e_1108_);
if (lean_obj_tag(v___x_1127_) == 1)
{
lean_object* v_val_1128_; lean_object* v_snd_1129_; lean_object* v_snd_1130_; lean_object* v_fst_1131_; lean_object* v_fst_1132_; lean_object* v_snd_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
lean_dec_ref(v_e_1108_);
v_val_1128_ = lean_ctor_get(v___x_1127_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___x_1127_, 1);
v_snd_1129_ = lean_ctor_get(v_val_1128_, 1);
v_snd_1130_ = lean_ctor_get(v_snd_1129_, 1);
lean_inc(v_snd_1130_);
v_fst_1131_ = lean_ctor_get(v_val_1128_, 0);
lean_inc(v_fst_1131_);
lean_dec(v_val_1128_);
v_fst_1132_ = lean_ctor_get(v_snd_1130_, 0);
lean_inc(v_fst_1132_);
v_snd_1133_ = lean_ctor_get(v_snd_1130_, 1);
lean_inc(v_snd_1133_);
lean_dec(v_snd_1130_);
lean_inc_ref(v_revAppArgs_1107_);
lean_inc_ref(v_revLams_1106_);
lean_inc_ref_n(v_00_u03c3s_1105_, 2);
v___x_1134_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_go(v_00_u03c3s_1105_, v_revLams_1106_, v_revAppArgs_1107_, v_fst_1132_);
v___x_1135_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_go(v_00_u03c3s_1105_, v_revLams_1106_, v_revAppArgs_1107_, v_snd_1133_);
v___x_1136_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_fst_1131_, v_00_u03c3s_1105_, v___x_1134_, v___x_1135_);
return v___x_1136_;
}
else
{
lean_dec(v___x_1127_);
if (lean_ptr_tag(v_e_1108_) == 6)
{
lean_object* v_binderName_1137_; lean_object* v_binderType_1138_; lean_object* v_body_1139_; uint8_t v_binderInfo_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v_binderName_1137_ = lean_ctor_get(v_e_1108_, 0);
lean_inc(v_binderName_1137_);
v_binderType_1138_ = lean_ctor_get(v_e_1108_, 1);
lean_inc_ref(v_binderType_1138_);
v_body_1139_ = lean_ctor_get(v_e_1108_, 2);
lean_inc_ref(v_body_1139_);
v_binderInfo_1140_ = lean_ctor_get_uint8(v_e_1108_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1108_, 3);
v___x_1141_ = lean_array_get_size(v_revAppArgs_1107_);
v___x_1142_ = lean_unsigned_to_nat(1u);
v___x_1143_ = lean_nat_sub(v___x_1141_, v___x_1142_);
v___x_1144_ = lean_nat_dec_lt(v___x_1143_, v___x_1141_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
lean_dec(v___x_1143_);
v___x_1145_ = lean_box(v_binderInfo_1140_);
v___x_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1146_, 0, v_binderType_1138_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
v___x_1147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1147_, 0, v_binderName_1137_);
lean_ctor_set(v___x_1147_, 1, v___x_1146_);
v___x_1148_ = lean_array_push(v_revLams_1106_, v___x_1147_);
v_revLams_1106_ = v___x_1148_;
v_e_1108_ = v_body_1139_;
goto _start;
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
lean_dec_ref(v_binderType_1138_);
lean_dec(v_binderName_1137_);
v___x_1150_ = lean_array_fget(v_revAppArgs_1107_, v___x_1143_);
lean_dec(v___x_1143_);
v___x_1151_ = lean_array_pop(v_revAppArgs_1107_);
v___x_1152_ = lean_expr_instantiate1(v_body_1139_, v___x_1150_);
lean_dec(v___x_1150_);
lean_dec_ref(v_body_1139_);
v_revAppArgs_1107_ = v___x_1151_;
v_e_1108_ = v___x_1152_;
goto _start;
}
}
else
{
if (lean_ptr_tag(v_e_1108_) == 5)
{
lean_object* v_fn_1154_; lean_object* v_arg_1155_; lean_object* v___x_1156_; 
v_fn_1154_ = lean_ctor_get(v_e_1108_, 0);
lean_inc_ref(v_fn_1154_);
v_arg_1155_ = lean_ctor_get(v_e_1108_, 1);
lean_inc_ref(v_arg_1155_);
lean_dec_ref_known(v_e_1108_, 2);
v___x_1156_ = lean_array_push(v_revAppArgs_1107_, v_arg_1155_);
v_revAppArgs_1107_ = v___x_1156_;
v_e_1108_ = v_fn_1154_;
goto _start;
}
else
{
lean_object* v___x_1158_; 
lean_dec_ref(v_00_u03c3s_1105_);
v___x_1158_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_wrap(v_revLams_1106_, v_revAppArgs_1107_, v_e_1108_);
lean_dec_ref(v_revAppArgs_1107_);
lean_dec_ref(v_revLams_1106_);
return v___x_1158_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps(lean_object* v_00_u03c3s_1161_, lean_object* v_hyps_1162_){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps___closed__0));
v___x_1164_ = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps_go(v_00_u03c3s_1161_, v___x_1163_, v___x_1163_, v_hyps_1162_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_betaPreservingHypNames(lean_object* v_00_u03c3s_x27_1165_, lean_object* v_e_1166_, lean_object* v_args_1167_){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1168_ = l_Lean_mkAppN(v_e_1166_, v_args_1167_);
v___x_1169_ = l_Lean_Elab_Tactic_Do_ProofMode_pushForallContextIntoHyps(v_00_u03c3s_x27_1165_, v___x_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_betaPreservingHypNames___boxed(lean_object* v_00_u03c3s_x27_1170_, lean_object* v_e_1171_, lean_object* v_args_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Lean_Elab_Tactic_Do_ProofMode_betaPreservingHypNames(v_00_u03c3s_x27_1170_, v_e_1171_, v_args_1172_);
lean_dec_ref(v_args_1172_);
return v_res_1173_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1175_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__0));
v___x_1176_ = l_Lean_stringToMessageData(v___x_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg(lean_object* v_upperBound_1177_, lean_object* v_a_1178_, lean_object* v_b_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
lean_object* v_a_1186_; uint8_t v___x_1191_; 
v___x_1191_ = lean_nat_dec_lt(v_a_1178_, v_upperBound_1177_);
if (v___x_1191_ == 0)
{
uint8_t v_tag_1192_; 
lean_dec(v_a_1178_);
v_tag_1192_ = 0;
struct lean_results_1 _res = {v_b_1179_, v_tag_1192_};
return _res;
}
else
{
lean_object* v___y_1193_; uint8_t v___y_1194_; 
lean_inc_ref(v_b_1179_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_b_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
lean_object* v___x_1195_; lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1195_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_TypeList_mkCons___closed__1));
v___x_1196_ = lean_unsigned_to_nat(3u);
v___x_1197_ = l_Lean_Expr_isAppOfArity(v___y_1193_, v___x_1195_, v___x_1196_);
if (v___x_1197_ == 0)
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; 
lean_dec(v___y_1193_);
v___x_1198_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___closed__1);
lean_inc_ref(v_b_1179_);
v___x_1199_ = l_Lean_MessageData_ofExpr(v_b_1179_);
v___x_1200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1198_);
lean_ctor_set(v___x_1200_, 1, v___x_1199_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(v___x_1200_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
lean_dec(v___y_1201_);
v_a_1186_ = v_b_1179_;
goto v___jp_1185_;
}
else
{
uint8_t v_tag_1203_; 
lean_dec_ref(v_b_1179_);
lean_dec(v_a_1178_);
v_tag_1203_ = 1;
struct lean_results_1 _res = {v___y_1201_, v_tag_1203_};
return _res;
}
}
else
{
lean_object* v___x_1204_; 
lean_dec_ref(v_b_1179_);
v___x_1204_ = l_Lean_Expr_appArg_x21(v___y_1193_);
lean_dec(v___y_1193_);
v_a_1186_ = v___x_1204_;
goto v___jp_1185_;
}
}
else
{
lean_dec_ref(v_b_1179_);
lean_dec(v_a_1178_);
struct lean_results_1 _res = {v___y_1193_, v___y_1194_};
return _res;
}
}
v___jp_1185_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_unsigned_to_nat(1u);
v___x_1188_ = lean_nat_add(v_a_1178_, v___x_1187_);
lean_dec(v_a_1178_);
v_a_1178_ = v___x_1188_;
v_b_1179_ = v_a_1186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg___boxed(lean_object* v_upperBound_1205_, lean_object* v_a_1206_, lean_object* v_b_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v_res_1213_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg(v_upperBound_1205_, v_a_1206_, v_b_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v_upperBound_1205_);
return v_res_1213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_dropStateList(lean_object* v_00_u03c3s_1214_, lean_object* v_n_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_unsigned_to_nat(0u);
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg(v_n_1215_, v___x_1221_, v_00_u03c3s_1214_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_dropStateList___boxed(lean_object* v_00_u03c3s_1224_, lean_object* v_n_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_dropStateList(v_00_u03c3s_1224_, v_n_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v_a_1229_);
lean_dec_ref(v_a_1228_);
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec(v_n_1225_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0(lean_object* v_upperBound_1232_, lean_object* v_inst_1233_, lean_object* v_R_1234_, lean_object* v_a_1235_, lean_object* v_b_1236_, lean_object* v_c_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___redArg(v_upperBound_1232_, v_a_1235_, v_b_1236_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0___boxed(lean_object* v_upperBound_1245_, lean_object* v_inst_1246_, lean_object* v_R_1247_, lean_object* v_a_1248_, lean_object* v_b_1249_, lean_object* v_c_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Do_ProofMode_dropStateList_spec__0(v_upperBound_1245_, v_inst_1246_, v_R_1247_, v_a_1248_, v_b_1249_, v_c_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v_upperBound_1245_);
return v_res_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(lean_object* v_H_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_fst_1260_; lean_object* v_snd_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
v_fst_1260_ = lean_ctor_get(v_a_1258_, 0);
v_snd_1261_ = lean_ctor_get(v_a_1258_, 1);
v___x_1262_ = lean_array_get_size(v_snd_1261_);
v___x_1263_ = lean_unsigned_to_nat(0u);
v___x_1264_ = lean_nat_dec_eq(v___x_1262_, v___x_1263_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; 
lean_inc_ref(v_H_1257_);
v___x_1265_ = l_Lean_Elab_Tactic_Do_ProofMode_parseEmptyHyp_x3f(v_H_1257_);
if (lean_obj_tag(v___x_1265_) == 1)
{
lean_object* v___x_1266_; uint8_t v_tag_1267_; 
lean_dec_ref_known(v___x_1265_, 1);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v_H_1257_);
lean_ctor_set(v___x_1266_, 1, v_a_1258_);
v_tag_1267_ = 0;
struct lean_results_1 _res = {v___x_1266_, v_tag_1267_};
return _res;
}
else
{
lean_object* v___x_1268_; 
lean_dec(v___x_1265_);
lean_inc_ref(v_H_1257_);
v___x_1268_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_H_1257_);
if (lean_obj_tag(v___x_1268_) == 1)
{
lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1311_; 
lean_inc(v_snd_1261_);
lean_inc(v_fst_1260_);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_a_1258_);
if (v_isSharedCheck_1311_ == 0)
{
lean_object* v_unused_1312_; lean_object* v_unused_1313_; 
v_unused_1312_ = lean_ctor_get(v_a_1258_, 1);
lean_dec(v_unused_1312_);
v_unused_1313_ = lean_ctor_get(v_a_1258_, 0);
lean_dec(v_unused_1313_);
v___x_1270_ = v_a_1258_;
v_isShared_1271_ = v_isSharedCheck_1311_;
goto v_resetjp_1269_;
}
else
{
lean_dec(v_a_1258_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1311_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v_val_1272_; lean_object* v_name_1273_; lean_object* v_uniq_1274_; lean_object* v_p_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1310_; 
v_val_1272_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_val_1272_);
lean_dec_ref_known(v___x_1268_, 1);
v_name_1273_ = lean_ctor_get(v_val_1272_, 0);
v_uniq_1274_ = lean_ctor_get(v_val_1272_, 1);
v_p_1275_ = lean_ctor_get(v_val_1272_, 2);
v_isSharedCheck_1310_ = !lean_is_exclusive(v_val_1272_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1277_ = v_val_1272_;
v_isShared_1278_ = v_isSharedCheck_1310_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_p_1275_);
lean_inc(v_uniq_1274_);
lean_inc(v_name_1273_);
lean_dec(v_val_1272_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1310_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v_idents_1280_; uint8_t v___x_1308_; 
v___x_1308_ = l_Lean_Name_hasMacroScopes(v_name_1273_);
if (v___x_1308_ == 0)
{
uint8_t v___x_1309_; 
v___x_1309_ = l_Lean_NameSet_contains(v_fst_1260_, v_name_1273_);
if (v___x_1309_ == 0)
{
lean_del_object(v___x_1277_);
lean_dec_ref(v_p_1275_);
lean_dec(v_uniq_1274_);
v_idents_1280_ = v_snd_1261_;
goto v___jp_1279_;
}
else
{
goto v___jp_1287_;
}
}
else
{
goto v___jp_1287_;
}
v___jp_1279_:
{
lean_object* v___x_1281_; lean_object* v___x_1283_; 
v___x_1281_ = l_Lean_NameSet_insert(v_fst_1260_, v_name_1273_);
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 1, v_idents_1280_);
lean_ctor_set(v___x_1270_, 0, v___x_1281_);
v___x_1283_ = v___x_1270_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_idents_1280_);
v___x_1283_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; uint8_t v_tag_1285_; 
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v_H_1257_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v_tag_1285_ = 0;
struct lean_results_1 _res = {v___x_1284_, v_tag_1285_};
return _res;
}
}
v___jp_1287_:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1288_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__2));
v___x_1289_ = lean_box(0);
v___x_1290_ = lean_unsigned_to_nat(1u);
v___x_1291_ = lean_nat_sub(v___x_1262_, v___x_1290_);
v___x_1292_ = lean_array_get_borrowed(v___x_1289_, v_snd_1261_, v___x_1291_);
lean_dec(v___x_1291_);
lean_inc(v___x_1292_);
v___x_1293_ = l_Lean_Syntax_isOfKind(v___x_1292_, v___x_1288_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; 
lean_del_object(v___x_1277_);
lean_dec_ref(v_p_1275_);
lean_dec(v_uniq_1274_);
v___x_1294_ = lean_array_pop(v_snd_1261_);
v_idents_1280_ = v___x_1294_;
goto v___jp_1279_;
}
else
{
lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1295_ = l_Lean_Syntax_getArg(v___x_1292_, v___x_1263_);
v___x_1296_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName___closed__6));
lean_inc(v___x_1295_);
v___x_1297_ = l_Lean_Syntax_isOfKind(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; 
lean_dec(v___x_1295_);
lean_del_object(v___x_1277_);
lean_dec_ref(v_p_1275_);
lean_dec(v_uniq_1274_);
v___x_1298_ = lean_array_pop(v_snd_1261_);
v_idents_1280_ = v___x_1298_;
goto v___jp_1279_;
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1301_; 
lean_dec(v_name_1273_);
lean_del_object(v___x_1270_);
lean_dec_ref(v_H_1257_);
v___x_1299_ = l_Lean_TSyntax_getId(v___x_1295_);
lean_dec(v___x_1295_);
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 0, v___x_1299_);
v___x_1301_ = v___x_1277_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_uniq_1274_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_p_1275_);
v___x_1301_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v_tag_1306_; 
v___x_1302_ = lean_array_pop(v_snd_1261_);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v_fst_1260_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_1301_);
v___x_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
lean_ctor_set(v___x_1305_, 1, v___x_1303_);
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___x_1305_, v_tag_1306_};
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
lean_object* v___x_1314_; 
lean_dec(v___x_1268_);
v___x_1314_ = l_Lean_Elab_Tactic_Do_ProofMode_parseAnd_x3f(v_H_1257_);
if (lean_obj_tag(v___x_1314_) == 1)
{
lean_object* v_val_1315_; lean_object* v_snd_1316_; lean_object* v_snd_1317_; lean_object* v_fst_1318_; lean_object* v_fst_1319_; lean_object* v_fst_1320_; lean_object* v_snd_1321_; lean_object* v___y_1322_; uint8_t v___y_1323_; 
lean_dec_ref(v_H_1257_);
v_val_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_val_1315_);
lean_dec_ref_known(v___x_1314_, 1);
v_snd_1316_ = lean_ctor_get(v_val_1315_, 1);
lean_inc(v_snd_1316_);
v_snd_1317_ = lean_ctor_get(v_snd_1316_, 1);
lean_inc(v_snd_1317_);
v_fst_1318_ = lean_ctor_get(v_val_1315_, 0);
lean_inc(v_fst_1318_);
lean_dec(v_val_1315_);
v_fst_1319_ = lean_ctor_get(v_snd_1316_, 0);
lean_inc(v_fst_1319_);
lean_dec(v_snd_1316_);
v_fst_1320_ = lean_ctor_get(v_snd_1317_, 0);
lean_inc(v_fst_1320_);
v_snd_1321_ = lean_ctor_get(v_snd_1317_, 1);
lean_inc(v_snd_1321_);
lean_dec(v_snd_1317_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(v_snd_1321_, v_a_1258_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
lean_object* v_fst_1324_; lean_object* v_snd_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
v_fst_1324_ = lean_ctor_get(v___y_1322_, 0);
lean_inc(v_fst_1324_);
v_snd_1325_ = lean_ctor_get(v___y_1322_, 1);
lean_inc(v_snd_1325_);
lean_dec(v___y_1322_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(v_fst_1320_, v_snd_1325_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 0)
{
lean_object* v_fst_1328_; lean_object* v_snd_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1338_; 
v_fst_1328_ = lean_ctor_get(v___y_1326_, 0);
v_snd_1329_ = lean_ctor_get(v___y_1326_, 1);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___y_1326_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1331_ = v___y_1326_;
v_isShared_1332_ = v_isSharedCheck_1338_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_snd_1329_);
lean_inc(v_fst_1328_);
lean_dec(v___y_1326_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1338_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1333_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_fst_1318_, v_fst_1319_, v_fst_1328_, v_fst_1324_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v___x_1333_);
v___x_1335_ = v___x_1331_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_snd_1329_);
v___x_1335_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
uint8_t v_tag_1336_; 
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
}
}
else
{
lean_dec(v_fst_1324_);
lean_dec(v_fst_1319_);
lean_dec(v_fst_1318_);
struct lean_results_1 _res = {v___y_1326_, v___y_1327_};
return _res;
}
}
else
{
lean_dec(v_fst_1320_);
lean_dec(v_fst_1319_);
lean_dec(v_fst_1318_);
struct lean_results_1 _res = {v___y_1322_, v___y_1323_};
return _res;
}
}
else
{
lean_object* v___x_1339_; uint8_t v_tag_1340_; 
lean_dec(v___x_1314_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v_H_1257_);
lean_ctor_set(v___x_1339_, 1, v_a_1258_);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v___x_1339_, v_tag_1340_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1341_; uint8_t v_tag_1342_; 
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v_H_1257_);
lean_ctor_set(v___x_1341_, 1, v_a_1258_);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg___boxed(lean_object* v_H_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(v_H_1343_, v_a_1344_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go(lean_object* v_H_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_){
_start:
{
return l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(v_H_1347_, v_a_1348_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___boxed(lean_object* v_H_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_){
_start:
{
lean_object* v_res_1363_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go(v_H_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_);
v_res_1363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1363_, 0, _res.v0);
}
lean_dec(v_a_1361_);
lean_dec_ref(v_a_1360_);
lean_dec(v_a_1359_);
lean_dec_ref(v_a_1358_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_spec__0(lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
if (!lean_is_scalar(v_a_1364_))
{
lean_object* v_head_1367_; lean_object* v_tail_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1377_; 
v_head_1367_ = lean_ctor_get(v_a_1364_, 0);
v_tail_1368_ = lean_ctor_get(v_a_1364_, 1);
v_isSharedCheck_1377_ = !lean_is_exclusive(v_a_1364_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1370_ = v_a_1364_;
v_isShared_1371_ = v_isSharedCheck_1377_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_tail_1368_);
lean_inc(v_head_1367_);
lean_dec(v_a_1364_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1377_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v___x_1372_; lean_object* v___x_1374_; 
v___x_1372_ = l_Lean_MessageData_ofSyntax(v_head_1367_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v_a_1365_);
lean_ctor_set(v___x_1370_, 0, v___x_1372_);
v___x_1374_ = v___x_1370_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v___x_1372_);
lean_ctor_set(v_reuseFailAlloc_1376_, 1, v_a_1365_);
v___x_1374_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
v_a_1364_ = v_tail_1368_;
v_a_1365_ = v___x_1374_;
goto _start;
}
}
}
else
{
lean_object* v___x_1366_; 
v___x_1366_ = l_List_reverse___redArg(v_a_1365_);
return v___x_1366_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__0));
v___x_1380_ = l_Lean_stringToMessageData(v___x_1379_);
return v___x_1380_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__2));
v___x_1383_ = l_Lean_stringToMessageData(v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps(lean_object* v_goal_1384_, lean_object* v_idents_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_){
_start:
{
lean_object* v_u_1391_; lean_object* v_00_u03c3s_1392_; lean_object* v_hyps_1393_; lean_object* v_target_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___y_1397_; uint8_t v___y_1398_; 
v_u_1391_ = lean_ctor_get(v_goal_1384_, 0);
v_00_u03c3s_1392_ = lean_ctor_get(v_goal_1384_, 1);
v_hyps_1393_ = lean_ctor_get(v_goal_1384_, 2);
v_target_1394_ = lean_ctor_get(v_goal_1384_, 3);
v___x_1395_ = l_Lean_NameSet_empty;
v___x_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
lean_ctor_set(v___x_1396_, 1, v_idents_1385_);
lean_inc_ref(v_hyps_1393_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_MGoal_0__Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_go___redArg(v_hyps_1393_, v___x_1396_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
lean_object* v_fst_1399_; lean_object* v_snd_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1434_; 
v_fst_1399_ = lean_ctor_get(v___y_1397_, 0);
v_snd_1400_ = lean_ctor_get(v___y_1397_, 1);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___y_1397_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1402_ = v___y_1397_;
v_isShared_1403_ = v_isSharedCheck_1434_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_snd_1400_);
lean_inc(v_fst_1399_);
lean_dec(v___y_1397_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1434_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v_snd_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1432_; 
v_snd_1407_ = lean_ctor_get(v_snd_1400_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_snd_1400_);
if (v_isSharedCheck_1432_ == 0)
{
lean_object* v_unused_1433_; 
v_unused_1433_ = lean_ctor_get(v_snd_1400_, 0);
lean_dec(v_unused_1433_);
v___x_1409_ = v_snd_1400_;
v_isShared_1410_ = v_isSharedCheck_1432_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_snd_1407_);
lean_dec(v_snd_1400_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1432_;
goto v_resetjp_1408_;
}
v___jp_1404_:
{
lean_object* v___x_1405_; uint8_t v_tag_1406_; 
v___x_1405_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1405_, 0, v_u_1391_);
lean_ctor_set(v___x_1405_, 1, v_00_u03c3s_1392_);
lean_ctor_set(v___x_1405_, 2, v_fst_1399_);
lean_ctor_set(v___x_1405_, 3, v_target_1394_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v___x_1411_ = lean_array_get_size(v_snd_1407_);
v___x_1412_ = lean_unsigned_to_nat(0u);
v___x_1413_ = lean_nat_dec_eq(v___x_1411_, v___x_1412_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1420_; 
lean_dec(v_fst_1399_);
v___x_1414_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__1);
v___x_1415_ = lean_array_to_list(v_snd_1407_);
v___x_1416_ = lean_box(0);
v___x_1417_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps_spec__0(v___x_1415_, v___x_1416_);
v___x_1418_ = l_Lean_MessageData_ofList(v___x_1417_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set_tag(v___x_1409_, 8);
lean_ctor_set(v___x_1409_, 1, v___x_1418_);
lean_ctor_set(v___x_1409_, 0, v___x_1414_);
v___x_1420_ = v___x_1409_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v___x_1418_);
v___x_1420_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
lean_object* v___x_1421_; lean_object* v___x_1423_; 
v___x_1421_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___closed__3);
if (v_isShared_1403_ == 0)
{
lean_ctor_set_tag(v___x_1402_, 8);
lean_ctor_set(v___x_1402_, 1, v___x_1421_);
lean_ctor_set(v___x_1402_, 0, v___x_1420_);
v___x_1423_ = v___x_1402_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v___x_1420_);
lean_ctor_set(v_reuseFailAlloc_1430_, 1, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; uint8_t v_tag_1429_; 
v___x_1424_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v_goal_1384_);
v___x_1425_ = l_Lean_MessageData_ofExpr(v___x_1424_);
v___x_1426_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1423_);
lean_ctor_set(v___x_1426_, 1, v___x_1425_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_checkHasType_spec__1___redArg(v___x_1426_, v_a_1386_, v_a_1387_, v_a_1388_, v_a_1389_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
v_tag_1429_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1429_};
return _res;
}
}
}
else
{
lean_inc_ref(v_target_1394_);
lean_inc_ref(v_00_u03c3s_1392_);
lean_inc(v_u_1391_);
lean_del_object(v___x_1409_);
lean_dec(v_snd_1407_);
lean_del_object(v___x_1402_);
lean_dec_ref(v_goal_1384_);
goto v___jp_1404_;
}
}
}
}
else
{
uint8_t v_tag_1435_; 
lean_dec_ref(v_goal_1384_);
v_tag_1435_ = 1;
struct lean_results_1 _res = {v___y_1397_, v_tag_1435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps___boxed(lean_object* v_goal_1436_, lean_object* v_idents_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_renameInaccessibleHyps(v_goal_1436_, v_idents_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_);
v_res_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1443_, 0, _res.v0);
}
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec_ref(v_a_1438_);
return v_res_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0(lean_object* v_stx_1444_, lean_object* v_lctx_1445_, lean_object* v_expectedType_x3f_1446_, lean_object* v_expr_1447_, uint8_t v_isBinder_1448_, lean_object* v_x_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v_tag_1461_; 
v___x_1455_ = lean_box(0);
v___x_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v_stx_1444_);
v___x_1457_ = 0;
v___x_1458_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1458_, 0, v___x_1456_);
lean_ctor_set(v___x_1458_, 1, v_lctx_1445_);
lean_ctor_set(v___x_1458_, 2, v_expectedType_x3f_1446_);
lean_ctor_set(v___x_1458_, 3, v_expr_1447_);
lean_ctor_set_uint8(v___x_1458_, sizeof(void*)*4, v_isBinder_1448_);
lean_ctor_set_uint8(v___x_1458_, sizeof(void*)*4 + 1, v___x_1457_);
v___x_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1458_);
v___x_1460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0___boxed(lean_object* v_stx_1462_, lean_object* v_lctx_1463_, lean_object* v_expectedType_x3f_1464_, lean_object* v_expr_1465_, lean_object* v_isBinder_1466_, lean_object* v_x_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
uint8_t v_isBinder_boxed_1473_; lean_object* v_res_1474_; 
v_isBinder_boxed_1473_ = lean_unbox(v_isBinder_1466_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0(v_stx_1462_, v_lctx_1463_, v_expectedType_x3f_1464_, v_expr_1465_, v_isBinder_boxed_1473_, v_x_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v_res_1474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1474_, 0, _res.v0);
}
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
return v_res_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1(lean_object* v___x_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 0;
struct lean_results_1 _res = {v___x_1475_, v_tag_1481_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1___boxed(lean_object* v___x_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v_res_1488_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__1(v___x_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v_res_1488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1488_, 0, _res.v0);
}
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
return v_res_1488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2(lean_object* v___x_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
uint8_t v_tag_1495_; 
v_tag_1495_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1495_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2___boxed(lean_object* v___x_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2(v___x_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
return v_res_1502_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1503_ = lean_unsigned_to_nat(32u);
v___x_1504_ = lean_mk_empty_array_with_capacity(v___x_1503_);
v___x_1505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1504_);
return v___x_1505_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1506_ = ((size_t)5ULL);
v___x_1507_ = lean_unsigned_to_nat(0u);
v___x_1508_ = lean_unsigned_to_nat(32u);
v___x_1509_ = lean_mk_empty_array_with_capacity(v___x_1508_);
v___x_1510_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__0);
v___x_1511_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1511_, 0, v___x_1510_);
lean_ctor_set(v___x_1511_, 1, v___x_1509_);
lean_ctor_set(v___x_1511_, 2, v___x_1507_);
lean_ctor_set(v___x_1511_, 3, v___x_1507_);
lean_ctor_set_usize(v___x_1511_, 4, v___x_1506_);
return v___x_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg(lean_object* v___y_1512_){
_start:
{
lean_object* v___x_1514_; lean_object* v_infoState_1515_; lean_object* v_trees_1516_; lean_object* v___x_1517_; lean_object* v_infoState_1518_; lean_object* v_env_1519_; lean_object* v_nextMacroScope_1520_; lean_object* v_ngen_1521_; lean_object* v_auxDeclNGen_1522_; lean_object* v_traceState_1523_; lean_object* v_cache_1524_; lean_object* v_recordedDeps_1525_; lean_object* v_messages_1526_; lean_object* v_snapshotTasks_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1548_; 
v___x_1514_ = lean_st_ref_get(v___y_1512_);
v_infoState_1515_ = lean_ctor_get(v___x_1514_, 8);
lean_inc_ref(v_infoState_1515_);
lean_dec(v___x_1514_);
v_trees_1516_ = lean_ctor_get(v_infoState_1515_, 2);
lean_inc_ref(v_trees_1516_);
lean_dec_ref(v_infoState_1515_);
v___x_1517_ = lean_st_ref_take(v___y_1512_);
v_infoState_1518_ = lean_ctor_get(v___x_1517_, 8);
v_env_1519_ = lean_ctor_get(v___x_1517_, 0);
v_nextMacroScope_1520_ = lean_ctor_get(v___x_1517_, 1);
v_ngen_1521_ = lean_ctor_get(v___x_1517_, 2);
v_auxDeclNGen_1522_ = lean_ctor_get(v___x_1517_, 3);
v_traceState_1523_ = lean_ctor_get(v___x_1517_, 4);
v_cache_1524_ = lean_ctor_get(v___x_1517_, 5);
v_recordedDeps_1525_ = lean_ctor_get(v___x_1517_, 6);
v_messages_1526_ = lean_ctor_get(v___x_1517_, 7);
v_snapshotTasks_1527_ = lean_ctor_get(v___x_1517_, 9);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1529_ = v___x_1517_;
v_isShared_1530_ = v_isSharedCheck_1548_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_snapshotTasks_1527_);
lean_inc(v_infoState_1518_);
lean_inc(v_messages_1526_);
lean_inc(v_recordedDeps_1525_);
lean_inc(v_cache_1524_);
lean_inc(v_traceState_1523_);
lean_inc(v_auxDeclNGen_1522_);
lean_inc(v_ngen_1521_);
lean_inc(v_nextMacroScope_1520_);
lean_inc(v_env_1519_);
lean_dec(v___x_1517_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1548_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
uint8_t v_enabled_1531_; lean_object* v_assignment_1532_; lean_object* v_lazyAssignment_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1546_; 
v_enabled_1531_ = lean_ctor_get_uint8(v_infoState_1518_, sizeof(void*)*3);
v_assignment_1532_ = lean_ctor_get(v_infoState_1518_, 0);
v_lazyAssignment_1533_ = lean_ctor_get(v_infoState_1518_, 1);
v_isSharedCheck_1546_ = !lean_is_exclusive(v_infoState_1518_);
if (v_isSharedCheck_1546_ == 0)
{
lean_object* v_unused_1547_; 
v_unused_1547_ = lean_ctor_get(v_infoState_1518_, 2);
lean_dec(v_unused_1547_);
v___x_1535_ = v_infoState_1518_;
v_isShared_1536_ = v_isSharedCheck_1546_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_lazyAssignment_1533_);
lean_inc(v_assignment_1532_);
lean_dec(v_infoState_1518_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1546_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v___x_1537_; lean_object* v___x_1539_; 
v___x_1537_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___closed__1);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 2, v___x_1537_);
v___x_1539_ = v___x_1535_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_assignment_1532_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_lazyAssignment_1533_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v___x_1537_);
lean_ctor_set_uint8(v_reuseFailAlloc_1545_, sizeof(void*)*3, v_enabled_1531_);
v___x_1539_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
lean_object* v___x_1541_; 
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 8, v___x_1539_);
v___x_1541_ = v___x_1529_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_env_1519_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v_nextMacroScope_1520_);
lean_ctor_set(v_reuseFailAlloc_1544_, 2, v_ngen_1521_);
lean_ctor_set(v_reuseFailAlloc_1544_, 3, v_auxDeclNGen_1522_);
lean_ctor_set(v_reuseFailAlloc_1544_, 4, v_traceState_1523_);
lean_ctor_set(v_reuseFailAlloc_1544_, 5, v_cache_1524_);
lean_ctor_set(v_reuseFailAlloc_1544_, 6, v_recordedDeps_1525_);
lean_ctor_set(v_reuseFailAlloc_1544_, 7, v_messages_1526_);
lean_ctor_set(v_reuseFailAlloc_1544_, 8, v___x_1539_);
lean_ctor_set(v_reuseFailAlloc_1544_, 9, v_snapshotTasks_1527_);
v___x_1541_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
lean_object* v___x_1542_; uint8_t v_tag_1543_; 
v___x_1542_ = lean_st_ref_put(v___y_1512_, v___x_1541_);
v_tag_1543_ = 0;
struct lean_results_1 _res = {v_trees_1516_, v_tag_1543_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg___boxed(lean_object* v___y_1549_, lean_object* v___y_1550_){
_start:
{
lean_object* v_res_1551_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg(v___y_1549_);
v_res_1551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1551_, 0, _res.v0);
}
lean_dec(v___y_1549_);
return v_res_1551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1(lean_object* v_mkInfoOnError_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___f_1557_, lean_object* v_mkInfo_1558_, lean_object* v_a_x3f_1559_){
_start:
{
if (!lean_is_scalar(v_a_x3f_1559_))
{
lean_object* v_val_1573_; lean_object* v___x_1574_; 
lean_dec_ref(v_mkInfoOnError_1552_);
v_val_1573_ = lean_ctor_get(v_a_x3f_1559_, 0);
lean_inc(v_val_1573_);
lean_dec_ref_known(v_a_x3f_1559_, 1);
lean_inc(v___y_1556_);
lean_inc_ref(v___y_1555_);
lean_inc(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1574_ = lean_apply_6(v_mkInfo_1558_, v_val_1573_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, lean_box(0));
if (lean_ptr_tag(v___x_1574_) == 0)
{
lean_object* v_a_1575_; lean_object* v___x_1576_; 
v_a_1575_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_a_1575_);
lean_dec_ref_known(v___x_1574_, 1);
lean_inc(v___y_1556_);
lean_inc_ref(v___y_1555_);
lean_inc(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1576_ = lean_apply_6(v___f_1557_, v_a_1575_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1576_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1576_);
lean_dec_ref(v___x_1576_);
return _res;
}
else
{
lean_object* v_a_1577_; uint8_t v_tag_1578_; 
lean_dec_ref(v___f_1557_);
v_a_1577_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_a_1577_);
lean_dec_ref_known(v___x_1574_, 1);
v_tag_1578_ = 1;
struct lean_results_1 _res = {v_a_1577_, v_tag_1578_};
return _res;
}
}
else
{
lean_object* v___x_1561_; 
lean_dec_ref(v_mkInfo_1558_);
lean_inc(v___y_1556_);
lean_inc_ref(v___y_1555_);
lean_inc(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1561_ = lean_apply_5(v_mkInfoOnError_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, lean_box(0));
if (lean_ptr_tag(v___x_1561_) == 0)
{
lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1570_; 
v_a_1562_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1570_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1570_ == 0)
{
v___x_1564_ = v___x_1561_;
v_isShared_1565_ = v_isSharedCheck_1570_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v___x_1561_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1570_;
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
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v_a_1562_);
v___x_1567_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
lean_object* v___x_1568_; 
lean_inc(v___y_1556_);
lean_inc_ref(v___y_1555_);
lean_inc(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1568_ = lean_apply_6(v___f_1557_, v___x_1567_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1568_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1568_);
lean_dec_ref(v___x_1568_);
return _res;
}
}
}
else
{
lean_object* v_a_1571_; uint8_t v_tag_1572_; 
lean_dec_ref(v___f_1557_);
v_a_1571_ = lean_ctor_get(v___x_1561_, 0);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1561_, 1);
v_tag_1572_ = 1;
struct lean_results_1 _res = {v_a_1571_, v_tag_1572_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1___boxed(lean_object* v_mkInfoOnError_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___f_1584_, lean_object* v_mkInfo_1585_, lean_object* v_a_x3f_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1(v_mkInfoOnError_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___f_1584_, v_mkInfo_1585_, v_a_x3f_1586_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
return v_res_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0(lean_object* v_a_1589_, lean_object* v_info_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v___x_1596_; lean_object* v_infoState_1597_; lean_object* v_env_1598_; lean_object* v_nextMacroScope_1599_; lean_object* v_ngen_1600_; lean_object* v_auxDeclNGen_1601_; lean_object* v_traceState_1602_; lean_object* v_cache_1603_; lean_object* v_recordedDeps_1604_; lean_object* v_messages_1605_; lean_object* v_snapshotTasks_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1644_; 
v___x_1596_ = lean_st_ref_take(v___y_1594_);
v_infoState_1597_ = lean_ctor_get(v___x_1596_, 8);
v_env_1598_ = lean_ctor_get(v___x_1596_, 0);
v_nextMacroScope_1599_ = lean_ctor_get(v___x_1596_, 1);
v_ngen_1600_ = lean_ctor_get(v___x_1596_, 2);
v_auxDeclNGen_1601_ = lean_ctor_get(v___x_1596_, 3);
v_traceState_1602_ = lean_ctor_get(v___x_1596_, 4);
v_cache_1603_ = lean_ctor_get(v___x_1596_, 5);
v_recordedDeps_1604_ = lean_ctor_get(v___x_1596_, 6);
v_messages_1605_ = lean_ctor_get(v___x_1596_, 7);
v_snapshotTasks_1606_ = lean_ctor_get(v___x_1596_, 9);
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1608_ = v___x_1596_;
v_isShared_1609_ = v_isSharedCheck_1644_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_snapshotTasks_1606_);
lean_inc(v_infoState_1597_);
lean_inc(v_messages_1605_);
lean_inc(v_recordedDeps_1604_);
lean_inc(v_cache_1603_);
lean_inc(v_traceState_1602_);
lean_inc(v_auxDeclNGen_1601_);
lean_inc(v_ngen_1600_);
lean_inc(v_nextMacroScope_1599_);
lean_inc(v_env_1598_);
lean_dec(v___x_1596_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1644_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
uint8_t v_enabled_1610_; lean_object* v_assignment_1611_; lean_object* v_lazyAssignment_1612_; lean_object* v_trees_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1643_; 
v_enabled_1610_ = lean_ctor_get_uint8(v_infoState_1597_, sizeof(void*)*3);
v_assignment_1611_ = lean_ctor_get(v_infoState_1597_, 0);
v_lazyAssignment_1612_ = lean_ctor_get(v_infoState_1597_, 1);
v_trees_1613_ = lean_ctor_get(v_infoState_1597_, 2);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_infoState_1597_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1615_ = v_infoState_1597_;
v_isShared_1616_ = v_isSharedCheck_1643_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_trees_1613_);
lean_inc(v_lazyAssignment_1612_);
lean_inc(v_assignment_1611_);
lean_dec(v_infoState_1597_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1643_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___y_1619_; 
v___x_1617_ = lean_box(0);
if (lean_ptr_tag(v_info_1590_) == 0)
{
lean_object* v_val_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1629_; 
v_val_1625_ = lean_ctor_get(v_info_1590_, 0);
lean_inc(v_val_1625_);
lean_dec_ref_known(v_info_1590_, 1);
v___x_1626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_val_1625_);
lean_ctor_set(v___x_1626_, 1, v_trees_1613_);
v___x_1627_ = l_Lean_PersistentArray_push___redArg(v_a_1589_, v___x_1626_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 2, v___x_1627_);
v___x_1629_ = v___x_1615_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_assignment_1611_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_lazyAssignment_1612_);
lean_ctor_set(v_reuseFailAlloc_1630_, 2, v___x_1627_);
lean_ctor_set_uint8(v_reuseFailAlloc_1630_, sizeof(void*)*3, v_enabled_1610_);
v___x_1629_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
v___y_1619_ = v___x_1629_;
goto v___jp_1618_;
}
}
else
{
lean_object* v_val_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1642_; 
lean_dec_ref(v_trees_1613_);
v_val_1631_ = lean_ctor_get(v_info_1590_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v_info_1590_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1633_ = v_info_1590_;
v_isShared_1634_ = v_isSharedCheck_1642_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_val_1631_);
lean_dec(v_info_1590_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1642_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set_tag(v___x_1633_, 2);
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_val_1631_);
v___x_1636_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1637_; lean_object* v___x_1639_; 
v___x_1637_ = l_Lean_PersistentArray_push___redArg(v_a_1589_, v___x_1636_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 2, v___x_1637_);
v___x_1639_ = v___x_1615_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_assignment_1611_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_lazyAssignment_1612_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v___x_1637_);
lean_ctor_set_uint8(v_reuseFailAlloc_1640_, sizeof(void*)*3, v_enabled_1610_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
v___y_1619_ = v___x_1639_;
goto v___jp_1618_;
}
}
}
}
v___jp_1618_:
{
lean_object* v___x_1621_; 
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 8, v___y_1619_);
v___x_1621_ = v___x_1608_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_env_1598_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_nextMacroScope_1599_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v_ngen_1600_);
lean_ctor_set(v_reuseFailAlloc_1624_, 3, v_auxDeclNGen_1601_);
lean_ctor_set(v_reuseFailAlloc_1624_, 4, v_traceState_1602_);
lean_ctor_set(v_reuseFailAlloc_1624_, 5, v_cache_1603_);
lean_ctor_set(v_reuseFailAlloc_1624_, 6, v_recordedDeps_1604_);
lean_ctor_set(v_reuseFailAlloc_1624_, 7, v_messages_1605_);
lean_ctor_set(v_reuseFailAlloc_1624_, 8, v___y_1619_);
lean_ctor_set(v_reuseFailAlloc_1624_, 9, v_snapshotTasks_1606_);
v___x_1621_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; uint8_t v_tag_1623_; 
v___x_1622_ = lean_st_ref_put(v___y_1594_, v___x_1621_);
v_tag_1623_ = 0;
struct lean_results_1 _res = {v___x_1617_, v_tag_1623_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0___boxed(lean_object* v_a_1645_, lean_object* v_info_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
lean_object* v_res_1652_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0(v_a_1645_, v_info_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_);
v_res_1652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1652_, 0, _res.v0);
}
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
return v_res_1652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg(lean_object* v_x_1653_, lean_object* v_mkInfo_1654_, lean_object* v_mkInfoOnError_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_){
_start:
{
lean_object* v___x_1661_; lean_object* v_infoState_1662_; uint8_t v_enabled_1663_; 
v___x_1661_ = lean_st_ref_get(v___y_1659_);
v_infoState_1662_ = lean_ctor_get(v___x_1661_, 8);
lean_inc_ref(v_infoState_1662_);
lean_dec(v___x_1661_);
v_enabled_1663_ = lean_ctor_get_uint8(v_infoState_1662_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1662_);
if (v_enabled_1663_ == 0)
{
lean_object* v___x_1664_; 
lean_dec_ref(v_mkInfoOnError_1655_);
lean_dec_ref(v_mkInfo_1654_);
lean_inc(v___y_1659_);
lean_inc_ref(v___y_1658_);
lean_inc(v___y_1657_);
lean_inc_ref(v___y_1656_);
v___x_1664_ = lean_apply_5(v_x_1653_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1664_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1664_);
lean_dec_ref(v___x_1664_);
return _res;
}
else
{
lean_object* v___y_1665_; uint8_t v___y_1666_; lean_object* v___f_1667_; lean_object* v_r_1668_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg(v___y_1659_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
v___f_1667_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1667_, 0, v___y_1665_);
lean_inc(v___y_1659_);
lean_inc_ref(v___y_1658_);
lean_inc(v___y_1657_);
lean_inc_ref(v___y_1656_);
v_r_1668_ = lean_apply_5(v_x_1653_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, lean_box(0));
if (lean_ptr_tag(v_r_1668_) == 0)
{
lean_object* v_a_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1680_; 
v_a_1669_ = lean_ctor_get(v_r_1668_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_r_1668_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1671_ = v_r_1668_;
v_isShared_1672_ = v_isSharedCheck_1680_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_a_1669_);
lean_dec(v_r_1668_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1680_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v___x_1674_; 
lean_inc(v_a_1669_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set_tag(v___x_1671_, 1);
v___x_1674_ = v___x_1671_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_a_1669_);
v___x_1674_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
lean_object* v___y_1675_; uint8_t v___y_1676_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1(v_mkInfoOnError_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___f_1667_, v_mkInfo_1654_, v___x_1674_);
v___y_1675_ = _res.v0;
v___y_1676_ = _res.v1;
}
if (v___y_1676_ == 0)
{
uint8_t v_tag_1677_; 
lean_dec(v___y_1675_);
v_tag_1677_ = 0;
struct lean_results_1 _res = {v_a_1669_, v_tag_1677_};
return _res;
}
else
{
uint8_t v_tag_1678_; 
lean_dec(v_a_1669_);
v_tag_1678_ = 1;
struct lean_results_1 _res = {v___y_1675_, v_tag_1678_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1681_; lean_object* v___x_1682_; lean_object* v___y_1683_; uint8_t v___y_1684_; 
v_a_1681_ = lean_ctor_get(v_r_1668_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v_r_1668_, 1);
v___x_1682_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___lam__1(v_mkInfoOnError_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___f_1667_, v_mkInfo_1654_, v___x_1682_);
v___y_1683_ = _res.v0;
v___y_1684_ = _res.v1;
}
if (v___y_1684_ == 0)
{
uint8_t v_tag_1685_; 
lean_dec(v___y_1683_);
v_tag_1685_ = 1;
struct lean_results_1 _res = {v_a_1681_, v_tag_1685_};
return _res;
}
else
{
uint8_t v_tag_1686_; 
lean_dec(v_a_1681_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1683_, v_tag_1686_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg___boxed(lean_object* v_x_1687_, lean_object* v_mkInfo_1688_, lean_object* v_mkInfoOnError_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg(v_x_1687_, v_mkInfo_1688_, v_mkInfoOnError_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
return v_res_1695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(lean_object* v_stx_1698_, lean_object* v_lctx_1699_, lean_object* v_expr_1700_, lean_object* v_expectedType_x3f_1701_, uint8_t v_isBinder_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_){
_start:
{
lean_object* v___x_1708_; lean_object* v___f_1709_; lean_object* v___f_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___f_1715_; 
v___x_1708_ = lean_box(v_isBinder_1702_);
lean_inc(v_expectedType_x3f_1701_);
lean_inc_ref(v_lctx_1699_);
lean_inc(v_stx_1698_);
v___f_1709_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1709_, 0, v_stx_1698_);
lean_closure_set(v___f_1709_, 1, v_lctx_1699_);
lean_closure_set(v___f_1709_, 2, v_expectedType_x3f_1701_);
lean_closure_set(v___f_1709_, 3, v_expr_1700_);
lean_closure_set(v___f_1709_, 4, v___x_1708_);
v___f_1710_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___closed__0));
v___x_1711_ = lean_box(0);
v___x_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
lean_ctor_set(v___x_1712_, 1, v_stx_1698_);
v___x_1713_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
lean_ctor_set(v___x_1713_, 1, v_lctx_1699_);
lean_ctor_set(v___x_1713_, 2, v_expectedType_x3f_1701_);
v___x_1714_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1713_);
v___f_1715_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___lam__2___boxed), 6, 1);
lean_closure_set(v___f_1715_, 0, v___x_1714_);
return l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg(v___f_1710_, v___f_1709_, v___f_1715_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___boxed(lean_object* v_stx_1718_, lean_object* v_lctx_1719_, lean_object* v_expr_1720_, lean_object* v_expectedType_x3f_1721_, lean_object* v_isBinder_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
uint8_t v_isBinder_boxed_1728_; lean_object* v_res_1729_; 
v_isBinder_boxed_1728_ = lean_unbox(v_isBinder_1722_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(v_stx_1718_, v_lctx_1719_, v_expr_1720_, v_expectedType_x3f_1721_, v_isBinder_boxed_1728_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_);
v_res_1729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1729_, 0, _res.v0);
}
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
return v_res_1729_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0(lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___redArg(v___y_1733_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0___boxed(lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_res_1742_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0_spec__0(v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_);
v_res_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1742_, 0, _res.v0);
}
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
return v_res_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0(lean_object* v_00_u03b1_1743_, lean_object* v_x_1744_, lean_object* v_mkInfo_1745_, lean_object* v_mkInfoOnError_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
return l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___redArg(v_x_1744_, v_mkInfo_1745_, v_mkInfoOnError_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0___boxed(lean_object* v_00_u03b1_1754_, lean_object* v_x_1755_, lean_object* v_mkInfo_1756_, lean_object* v_mkInfoOnError_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoContext_x27___at___00Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo_spec__0(v_00_u03b1_1754_, v_x_1755_, v_mkInfo_1756_, v_mkInfoOnError_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(lean_object* v_stx_1770_, lean_object* v_00_u03c3s_1771_, lean_object* v_hyp_1772_, uint8_t v_isBinder_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_){
_start:
{
lean_object* v_lctx_1779_; lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v_lctx_1779_ = lean_ctor_get(v_a_1774_, 2);
v___x_1780_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___x_1780_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_object* v_name_1783_; lean_object* v_uniq_1784_; lean_object* v_p_1785_; lean_object* v___x_1786_; uint8_t v___x_1787_; uint8_t v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v_name_1783_ = lean_ctor_get(v_hyp_1772_, 0);
lean_inc(v_name_1783_);
v_uniq_1784_ = lean_ctor_get(v_hyp_1772_, 1);
lean_inc_n(v_uniq_1784_, 2);
v_p_1785_ = lean_ctor_get(v_hyp_1772_, 2);
lean_inc_ref(v_p_1785_);
lean_dec_ref(v_hyp_1772_);
v___x_1786_ = l_Lean_mkAppB(v___y_1781_, v_00_u03c3s_1771_, v_p_1785_);
v___x_1787_ = 0;
v___x_1788_ = 0;
lean_inc_ref(v___x_1786_);
lean_inc_ref(v_lctx_1779_);
v___x_1789_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_1779_, v_uniq_1784_, v_name_1783_, v___x_1786_, v___x_1787_, v___x_1788_);
v___x_1790_ = l_Lean_Expr_fvar___override(v_uniq_1784_);
v___x_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1786_);
return l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(v_stx_1770_, v___x_1789_, v___x_1790_, v___x_1791_, v_isBinder_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
}
else
{
uint8_t v_tag_1794_; 
lean_dec_ref(v_hyp_1772_);
lean_dec_ref(v_00_u03c3s_1771_);
lean_dec(v_stx_1770_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1794_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo___boxed(lean_object* v_stx_1795_, lean_object* v_00_u03c3s_1796_, lean_object* v_hyp_1797_, lean_object* v_isBinder_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_){
_start:
{
uint8_t v_isBinder_boxed_1804_; lean_object* v_res_1805_; 
v_isBinder_boxed_1804_ = lean_unbox(v_isBinder_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v_stx_1795_, v_00_u03c3s_1796_, v_hyp_1797_, v_isBinder_boxed_1804_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_);
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec_ref(v_a_1799_);
return v_res_1805_;
}
}
lean_object* runtime_initialize_Std_Do_SPred_DerivedLaws(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_Do_ProofMode(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Do_SPred_DerivedLaws(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_Do_ProofMode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default = _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default();
lean_mark_persistent(l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal_default);
l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal = _init_l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal();
lean_mark_persistent(l_Lean_Elab_Tactic_Do_ProofMode_instInhabitedMGoal);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Do_SPred_DerivedLaws(uint8_t builtin);
lean_object* initialize_Std_Tactic_Do_ProofMode(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Do_SPred_DerivedLaws(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_Do_ProofMode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
}
#ifdef __cplusplus
}
#endif
