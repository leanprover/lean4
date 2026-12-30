// Lean compiler output
// Module: Lean.Elab.Tactic.RCases
// Imports: public import Lean.Elab.Tactic.ElabTerm import Lean.Elab.Tactic.Induction import Lean.Meta.Tactic.Replace import Init.Omega import Lean.Elab.Binders import Lean.Meta.Tactic.Generalize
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Syntax_instRepr_repr(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_mkTargetView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_ensureHasType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_exprToSyntax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_generalize(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClearMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_append(lean_object*, lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_getFVarsToGeneralize(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getElimInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_ElimApp_mkElimApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_ElimApp_setMotiveArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_intro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_throwTypeMismatchError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_paren(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_bracket(lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x3f___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__0_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__0_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__0_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__1_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unusedRCasesPattern"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__1_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__1_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__0_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__1_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(241, 110, 176, 132, 250, 17, 111, 167)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__3_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "enable the 'unused rcases pattern' linter"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__3_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__3_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__4_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__3_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__4_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__4_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "RCases"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(110, 201, 5, 192, 82, 140, 48, 247)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__0_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(147, 223, 250, 211, 237, 138, 169, 175)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__1_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(20, 239, 52, 188, 35, 247, 154, 203)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_linter_unusedRCasesPattern;
static lean_once_cell_t l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rcasesPat"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "one"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(186, 152, 172, 228, 11, 240, 156, 168)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "rcasesPatMed"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 13, 65, 195, 228, 27, 47, 149)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "rcasesPatLo"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 222, 245, 138, 122, 92, 170, 214)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rintroPat"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 93, 179, 129, 121, 199, 215, 253)}};
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 214, 202, 122, 59, 249, 35, 61)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_paren_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_paren_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_one_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_one_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_clear_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_clear_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_explicit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_explicit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_typed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_typed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_tuple_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_tuple_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_alts_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_alts_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.paren"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__0_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.one"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__5_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.clear"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__8_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.explicit"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__11_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__13_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.typed"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__14_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__15_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__16 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__16_value;
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.tuple"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__17_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__17_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__18_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__18_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__19 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__19_value;
static const lean_string_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__9_value;
static const lean_string_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__6_value;
static const lean_ctor_object l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Elab.Tactic.RCases.RCasesPatt.alts"};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__20_value)}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__21 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__21_value;
static const lean_ctor_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__21_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__22 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__22_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_RCases_instReprRCasesPatt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt = (const lean_object*)&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_ref(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_ref___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asAlts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_x27(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081Core(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081Core(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__8_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__11_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " | "};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__12_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__13_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__14_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Tactic `rcases` failed: `"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "` is not a free variable"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__0_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__0_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__2_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "` is not an inductive datatype"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.Tactic.RCases"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.rcasesCore"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0;
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__3_value),LEAN_SCALAR_PTR_LITERAL(150, 213, 121, 152, 109, 27, 137, 60)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__0_value;
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Tactic `rcases` failed: scrutinee"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__2_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed__const__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ignore"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 25, 234, 135, 235, 67, 128, 26)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "clear"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(106, 140, 213, 205, 205, 202, 106, 99)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__4_value),LEAN_SCALAR_PTR_LITERAL(176, 12, 240, 143, 52, 56, 179, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tuple"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__6_value),LEAN_SCALAR_PTR_LITERAL(50, 241, 13, 230, 132, 227, 26, 91)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 181, 165, 225, 136, 177, 169, 19)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__8_value),LEAN_SCALAR_PTR_LITERAL(201, 230, 23, 208, 164, 113, 201, 132)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__10_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__11_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__0_value;
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_RCases_rcases___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_RCases_rcases___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_RCases_rcases___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0_value)} };
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "binder"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 93, 179, 129, 121, 199, 215, 253)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 86, 105, 110, 83, 1, 132, 81)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_expandRIntroPats(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_expandRIntroPats___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rintro___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rintro___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rintro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rintro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rcases"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 76, 101, 33, 30, 11, 121, 59)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__1_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__3_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__4_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(122, 52, 29, 174, 40, 151, 224, 90)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(27, 179, 90, 171, 127, 72, 101, 110)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__6_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(38, 117, 212, 174, 24, 179, 108, 47)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__7_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__6_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(84, 219, 0, 232, 118, 1, 211, 207)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__8_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(1, 24, 171, 126, 91, 218, 61, 233)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__9_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__8_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(78, 47, 146, 235, 255, 63, 27, 133)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "evalRCases"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(68, 30, 19, 113, 199, 28, 14, 204)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "obtain"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 177, 143, 165, 56, 37, 104, 113)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "this"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__2_value),LEAN_SCALAR_PTR_LITERAL(38, 116, 214, 236, 212, 160, 188, 150)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 140, .m_capacity = 140, .m_length = 131, .m_data = "`obtain` requires either an expected type or a value.\nusage: `obtain ⟨patt⟩\? : type (:= val)\?` or `obtain ⟨patt⟩\? (: type)\? := val`"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "evalObtain"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 145, 236, 142, 97, 1, 16, 15)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rintro"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__5_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__7_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 254, 242, 235, 94, 162, 254, 146)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "evalRIntro"};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 67, 34, 189, 79, 70, 53, 44)}};
static const lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__2_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_));
v___x_45_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__4_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_));
v___x_46_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn___closed__9_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4__spec__0(v___x_44_, v___x_45_, v___x_46_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4____boxed(lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4_();
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
return v_res_50_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0(void){
_start:
{
uint8_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = 0;
v___x_52_ = lean_box(0);
v___x_53_ = l_Lean_SourceInfo_fromRef(v___x_52_, v___x_51_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0(lean_object* v_stx_63_){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_64_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0, &l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0);
v___x_65_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4));
v___x_66_ = l_Lean_Syntax_node1(v___x_64_, v___x_65_, v_stx_63_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0(lean_object* v_stx_78_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_79_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0, &l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0);
v___x_80_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1));
v___x_81_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3));
v___x_82_ = l_Lean_Syntax_node1(v___x_79_, v___x_81_, v_stx_78_);
v___x_83_ = l_Lean_Syntax_node1(v___x_79_, v___x_80_, v___x_82_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Array_mkArray0___redArg();
return v___x_92_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_93_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2, &l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__2);
v___x_94_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3));
v___x_95_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0, &l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0);
v___x_96_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
lean_ctor_set(v___x_96_, 1, v___x_94_);
lean_ctor_set(v___x_96_, 2, v___x_93_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0(lean_object* v_stx_97_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_98_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0, &l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0);
v___x_99_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1));
v___x_100_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3, &l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__3);
v___x_101_ = l_Lean_Syntax_node2(v___x_98_, v___x_99_, v_stx_97_, v___x_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0(lean_object* v_stx_111_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0, &l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__0);
v___x_113_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1));
v___x_114_ = l_Lean_Syntax_node1(v___x_112_, v___x_113_, v_stx_111_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorIdx___impl(lean_object* v_x_117_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lean_obj_tag_nat(v_x_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorIdx___impl___boxed(lean_object* v_x_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorIdx___impl(v_x_119_);
lean_dec_ref(v_x_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(lean_object* v_t_121_, lean_object* v_k_122_){
_start:
{
switch(lean_ptr_tag(v_t_121_))
{
case 0:
{
lean_object* v_ref_123_; lean_object* v_a_124_; lean_object* v___x_125_; 
v_ref_123_ = lean_ctor_get(v_t_121_, 0);
lean_inc(v_ref_123_);
v_a_124_ = lean_ctor_get(v_t_121_, 1);
lean_inc_ref(v_a_124_);
lean_dec_ref_known(v_t_121_, 2);
v___x_125_ = lean_apply_2(v_k_122_, v_ref_123_, v_a_124_);
return v___x_125_;
}
case 2:
{
lean_object* v_ref_126_; lean_object* v___x_127_; 
v_ref_126_ = lean_ctor_get(v_t_121_, 0);
lean_inc(v_ref_126_);
lean_dec_ref_known(v_t_121_, 1);
v___x_127_ = lean_apply_1(v_k_122_, v_ref_126_);
return v___x_127_;
}
case 3:
{
lean_object* v_ref_128_; lean_object* v_a_129_; lean_object* v___x_130_; 
v_ref_128_ = lean_ctor_get(v_t_121_, 0);
lean_inc(v_ref_128_);
v_a_129_ = lean_ctor_get(v_t_121_, 1);
lean_inc_ref(v_a_129_);
lean_dec_ref_known(v_t_121_, 2);
v___x_130_ = lean_apply_2(v_k_122_, v_ref_128_, v_a_129_);
return v___x_130_;
}
case 4:
{
lean_object* v_ref_131_; lean_object* v_a_132_; lean_object* v_a_133_; lean_object* v___x_134_; 
v_ref_131_ = lean_ctor_get(v_t_121_, 0);
lean_inc(v_ref_131_);
v_a_132_ = lean_ctor_get(v_t_121_, 1);
lean_inc_ref(v_a_132_);
v_a_133_ = lean_ctor_get(v_t_121_, 2);
lean_inc(v_a_133_);
lean_dec_ref_known(v_t_121_, 3);
v___x_134_ = lean_apply_3(v_k_122_, v_ref_131_, v_a_132_, v_a_133_);
return v___x_134_;
}
default: 
{
lean_object* v_ref_135_; lean_object* v_a_136_; lean_object* v___x_137_; 
v_ref_135_ = lean_ctor_get(v_t_121_, 0);
lean_inc(v_ref_135_);
v_a_136_ = lean_ctor_get(v_t_121_, 1);
lean_inc(v_a_136_);
lean_dec_ref(v_t_121_);
v___x_137_ = lean_apply_2(v_k_122_, v_ref_135_, v_a_136_);
return v___x_137_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim(lean_object* v_motive__1_138_, lean_object* v_ctorIdx_139_, lean_object* v_t_140_, lean_object* v_h_141_, lean_object* v_k_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_140_, v_k_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___boxed(lean_object* v_motive__1_144_, lean_object* v_ctorIdx_145_, lean_object* v_t_146_, lean_object* v_h_147_, lean_object* v_k_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim(v_motive__1_144_, v_ctorIdx_145_, v_t_146_, v_h_147_, v_k_148_);
lean_dec(v_ctorIdx_145_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_paren_elim___redArg(lean_object* v_t_150_, lean_object* v_paren_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_150_, v_paren_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_paren_elim(lean_object* v_motive__1_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_paren_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_154_, v_paren_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_one_elim___redArg(lean_object* v_t_158_, lean_object* v_one_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_158_, v_one_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_one_elim(lean_object* v_motive__1_161_, lean_object* v_t_162_, lean_object* v_h_163_, lean_object* v_one_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_162_, v_one_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_clear_elim___redArg(lean_object* v_t_166_, lean_object* v_clear_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_166_, v_clear_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_clear_elim(lean_object* v_motive__1_169_, lean_object* v_t_170_, lean_object* v_h_171_, lean_object* v_clear_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_170_, v_clear_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_explicit_elim___redArg(lean_object* v_t_174_, lean_object* v_explicit_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_174_, v_explicit_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_explicit_elim(lean_object* v_motive__1_177_, lean_object* v_t_178_, lean_object* v_h_179_, lean_object* v_explicit_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_178_, v_explicit_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_typed_elim___redArg(lean_object* v_t_182_, lean_object* v_typed_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_182_, v_typed_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_typed_elim(lean_object* v_motive__1_185_, lean_object* v_t_186_, lean_object* v_h_187_, lean_object* v_typed_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_186_, v_typed_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_tuple_elim___redArg(lean_object* v_t_190_, lean_object* v_tuple_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_190_, v_tuple_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_tuple_elim(lean_object* v_motive__1_193_, lean_object* v_t_194_, lean_object* v_h_195_, lean_object* v_tuple_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_194_, v_tuple_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_alts_elim___redArg(lean_object* v_t_198_, lean_object* v_alts_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_198_, v_alts_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_RCasesPatt_alts_elim(lean_object* v_motive__1_201_, lean_object* v_t_202_, lean_object* v_h_203_, lean_object* v_alts_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l_Lean_Elab_Tactic_RCases_RCasesPatt_ctorElim___redArg(v_t_202_, v_alts_204_);
return v___x_205_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = lean_unsigned_to_nat(2u);
v___x_213_ = lean_nat_to_int(v___x_212_);
return v___x_213_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_unsigned_to_nat(1u);
v___x_215_ = lean_nat_to_int(v___x_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_255_, lean_object* v_x_256_, lean_object* v_x_257_){
_start:
{
if (!lean_is_scalar(v_x_257_))
{
lean_object* v_head_258_; lean_object* v_tail_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_270_; 
v_head_258_ = lean_ctor_get(v_x_257_, 0);
v_tail_259_ = lean_ctor_get(v_x_257_, 1);
v_isSharedCheck_270_ = !lean_is_exclusive(v_x_257_);
if (v_isSharedCheck_270_ == 0)
{
v___x_261_ = v_x_257_;
v_isShared_262_ = v_isSharedCheck_270_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_tail_259_);
lean_inc(v_head_258_);
lean_dec(v_x_257_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_270_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_264_; 
lean_inc(v_x_255_);
if (v_isShared_262_ == 0)
{
lean_ctor_set_tag(v___x_261_, 5);
lean_ctor_set(v___x_261_, 1, v_x_255_);
lean_ctor_set(v___x_261_, 0, v_x_256_);
v___x_264_ = v___x_261_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_x_256_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_x_255_);
v___x_264_ = v_reuseFailAlloc_269_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_head_258_, v___x_265_);
v___x_267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_264_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v_x_256_ = v___x_267_;
v_x_257_ = v_tail_259_;
goto _start;
}
}
}
else
{
lean_dec(v_x_255_);
return v_x_256_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1(lean_object* v_x_271_, lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
if (!lean_is_scalar(v_x_273_))
{
lean_object* v_head_274_; lean_object* v_tail_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_286_; 
v_head_274_ = lean_ctor_get(v_x_273_, 0);
v_tail_275_ = lean_ctor_get(v_x_273_, 1);
v_isSharedCheck_286_ = !lean_is_exclusive(v_x_273_);
if (v_isSharedCheck_286_ == 0)
{
v___x_277_ = v_x_273_;
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_tail_275_);
lean_inc(v_head_274_);
lean_dec(v_x_273_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
lean_inc(v_x_271_);
if (v_isShared_278_ == 0)
{
lean_ctor_set_tag(v___x_277_, 5);
lean_ctor_set(v___x_277_, 1, v_x_271_);
lean_ctor_set(v___x_277_, 0, v_x_272_);
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_x_272_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_x_271_);
v___x_280_ = v_reuseFailAlloc_285_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_head_274_, v___x_281_);
v___x_283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_280_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1_spec__3(v_x_271_, v___x_283_, v_tail_275_);
return v___x_284_;
}
}
}
else
{
lean_dec(v_x_271_);
return v_x_272_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0(lean_object* v_x_287_, lean_object* v_x_288_){
_start:
{
if (!lean_is_scalar(v_x_287_))
{
lean_object* v_tail_290_; 
v_tail_290_ = lean_ctor_get(v_x_287_, 1);
if (!lean_is_scalar(v_tail_290_))
{
lean_object* v_head_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
lean_inc_ref(v_tail_290_);
v_head_293_ = lean_ctor_get(v_x_287_, 0);
lean_inc(v_head_293_);
lean_dec_ref_known(v_x_287_, 2);
v___x_294_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0___lam__0(v_head_293_);
v___x_295_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0_spec__1(v_x_288_, v___x_294_, v_tail_290_);
return v___x_295_;
}
else
{
lean_object* v_head_291_; lean_object* v___x_292_; 
lean_dec(v_x_288_);
v_head_291_ = lean_ctor_get(v_x_287_, 0);
lean_inc(v_head_291_);
lean_dec_ref_known(v_x_287_, 2);
v___x_292_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0___lam__0(v_head_291_);
return v___x_292_;
}
}
else
{
lean_object* v___x_289_; 
lean_dec(v_x_288_);
v___x_289_ = lean_box(0);
return v___x_289_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = ((lean_object*)(l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__2));
v___x_298_ = lean_string_length(v___x_297_);
return v___x_298_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = lean_obj_once(&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__7);
v___x_300_ = lean_nat_to_int(v___x_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg(lean_object* v_a_306_){
_start:
{
if (!lean_is_scalar(v_a_306_))
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; lean_object* v___x_317_; 
v___x_308_ = ((lean_object*)(l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__5));
v___x_309_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0(v_a_306_, v___x_308_);
v___x_310_ = lean_obj_once(&l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__8);
v___x_311_ = ((lean_object*)(l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__9));
v___x_312_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v___x_309_);
v___x_313_ = ((lean_object*)(l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__10));
v___x_314_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_314_, 0, v___x_312_);
lean_ctor_set(v___x_314_, 1, v___x_313_);
v___x_315_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_310_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = 0;
v___x_317_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*1, v___x_316_);
return v___x_317_;
}
else
{
lean_object* v___x_307_; 
v___x_307_ = ((lean_object*)(l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg___closed__1));
return v___x_307_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(lean_object* v_x_324_, lean_object* v_prec_325_){
_start:
{
switch(lean_ptr_tag(v_x_324_))
{
case 0:
{
lean_object* v_ref_326_; lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_350_; 
v_ref_326_ = lean_ctor_get(v_x_324_, 0);
v_a_327_ = lean_ctor_get(v_x_324_, 1);
v_isSharedCheck_350_ = !lean_is_exclusive(v_x_324_);
if (v_isSharedCheck_350_ == 0)
{
v___x_329_ = v_x_324_;
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_inc(v_ref_326_);
lean_dec(v_x_324_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___y_333_; uint8_t v___x_347_; 
v___x_331_ = lean_unsigned_to_nat(1024u);
v___x_347_ = lean_nat_dec_le(v___x_331_, v_prec_325_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; 
v___x_348_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_333_ = v___x_348_;
goto v___jp_332_;
}
else
{
lean_object* v___x_349_; 
v___x_349_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_333_ = v___x_349_;
goto v___jp_332_;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_334_ = lean_box(1);
v___x_335_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__2));
v___x_336_ = l_Lean_Syntax_instRepr_repr(v_ref_326_, v___x_331_);
if (v_isShared_330_ == 0)
{
lean_ctor_set_tag(v___x_329_, 5);
lean_ctor_set(v___x_329_, 1, v___x_336_);
lean_ctor_set(v___x_329_, 0, v___x_335_);
v___x_338_ = v___x_329_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v___x_336_);
v___x_338_ = v_reuseFailAlloc_346_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_339_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v___x_334_);
v___x_340_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_a_327_, v___x_331_);
v___x_341_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_339_);
lean_ctor_set(v___x_341_, 1, v___x_340_);
lean_inc(v___y_333_);
v___x_342_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_342_, 0, v___y_333_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
v___x_343_ = 0;
v___x_344_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_344_, 0, v___x_342_);
lean_ctor_set_uint8(v___x_344_, sizeof(void*)*1, v___x_343_);
v___x_345_ = l_Repr_addAppParen(v___x_344_, v_prec_325_);
return v___x_345_;
}
}
}
}
case 1:
{
lean_object* v_ref_351_; lean_object* v_a_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_376_; 
v_ref_351_ = lean_ctor_get(v_x_324_, 0);
v_a_352_ = lean_ctor_get(v_x_324_, 1);
v_isSharedCheck_376_ = !lean_is_exclusive(v_x_324_);
if (v_isSharedCheck_376_ == 0)
{
v___x_354_ = v_x_324_;
v_isShared_355_ = v_isSharedCheck_376_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_a_352_);
lean_inc(v_ref_351_);
lean_dec(v_x_324_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_376_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___y_357_; lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = lean_unsigned_to_nat(1024u);
v___x_373_ = lean_nat_dec_le(v___x_372_, v_prec_325_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; 
v___x_374_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_357_ = v___x_374_;
goto v___jp_356_;
}
else
{
lean_object* v___x_375_; 
v___x_375_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_357_ = v___x_375_;
goto v___jp_356_;
}
v___jp_356_:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_358_ = lean_box(1);
v___x_359_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__7));
v___x_360_ = lean_unsigned_to_nat(1024u);
v___x_361_ = l_Lean_Syntax_instRepr_repr(v_ref_351_, v___x_360_);
if (v_isShared_355_ == 0)
{
lean_ctor_set_tag(v___x_354_, 5);
lean_ctor_set(v___x_354_, 1, v___x_361_);
lean_ctor_set(v___x_354_, 0, v___x_359_);
v___x_363_ = v___x_354_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v___x_361_);
v___x_363_ = v_reuseFailAlloc_371_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_364_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
lean_ctor_set(v___x_364_, 1, v___x_358_);
v___x_365_ = l_Lean_Name_reprPrec(v_a_352_, v___x_360_);
v___x_366_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_366_, 0, v___x_364_);
lean_ctor_set(v___x_366_, 1, v___x_365_);
lean_inc(v___y_357_);
v___x_367_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_367_, 0, v___y_357_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
v___x_368_ = 0;
v___x_369_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_369_, 0, v___x_367_);
lean_ctor_set_uint8(v___x_369_, sizeof(void*)*1, v___x_368_);
v___x_370_ = l_Repr_addAppParen(v___x_369_, v_prec_325_);
return v___x_370_;
}
}
}
}
case 2:
{
lean_object* v_ref_377_; lean_object* v___y_379_; lean_object* v___x_388_; uint8_t v___x_389_; 
v_ref_377_ = lean_ctor_get(v_x_324_, 0);
lean_inc(v_ref_377_);
lean_dec_ref_known(v_x_324_, 1);
v___x_388_ = lean_unsigned_to_nat(1024u);
v___x_389_ = lean_nat_dec_le(v___x_388_, v_prec_325_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; 
v___x_390_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_379_ = v___x_390_;
goto v___jp_378_;
}
else
{
lean_object* v___x_391_; 
v___x_391_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_379_ = v___x_391_;
goto v___jp_378_;
}
v___jp_378_:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_380_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__10));
v___x_381_ = lean_unsigned_to_nat(1024u);
v___x_382_ = l_Lean_Syntax_instRepr_repr(v_ref_377_, v___x_381_);
v___x_383_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_380_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
lean_inc(v___y_379_);
v___x_384_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_384_, 0, v___y_379_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
v___x_385_ = 0;
v___x_386_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_386_, 0, v___x_384_);
lean_ctor_set_uint8(v___x_386_, sizeof(void*)*1, v___x_385_);
v___x_387_ = l_Repr_addAppParen(v___x_386_, v_prec_325_);
return v___x_387_;
}
}
case 3:
{
lean_object* v_ref_392_; lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_416_; 
v_ref_392_ = lean_ctor_get(v_x_324_, 0);
v_a_393_ = lean_ctor_get(v_x_324_, 1);
v_isSharedCheck_416_ = !lean_is_exclusive(v_x_324_);
if (v_isSharedCheck_416_ == 0)
{
v___x_395_ = v_x_324_;
v_isShared_396_ = v_isSharedCheck_416_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_inc(v_ref_392_);
lean_dec(v_x_324_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_416_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_397_; lean_object* v___y_399_; uint8_t v___x_413_; 
v___x_397_ = lean_unsigned_to_nat(1024u);
v___x_413_ = lean_nat_dec_le(v___x_397_, v_prec_325_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; 
v___x_414_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_399_ = v___x_414_;
goto v___jp_398_;
}
else
{
lean_object* v___x_415_; 
v___x_415_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_399_ = v___x_415_;
goto v___jp_398_;
}
v___jp_398_:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_400_ = lean_box(1);
v___x_401_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__13));
v___x_402_ = l_Lean_Syntax_instRepr_repr(v_ref_392_, v___x_397_);
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_402_);
lean_ctor_set(v___x_395_, 0, v___x_401_);
v___x_404_ = v___x_395_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v___x_402_);
v___x_404_ = v_reuseFailAlloc_412_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_405_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_404_);
lean_ctor_set(v___x_405_, 1, v___x_400_);
v___x_406_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_a_393_, v___x_397_);
v___x_407_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
lean_inc(v___y_399_);
v___x_408_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_408_, 0, v___y_399_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = 0;
v___x_410_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set_uint8(v___x_410_, sizeof(void*)*1, v___x_409_);
v___x_411_ = l_Repr_addAppParen(v___x_410_, v_prec_325_);
return v___x_411_;
}
}
}
}
case 4:
{
lean_object* v_ref_417_; lean_object* v_a_418_; lean_object* v_a_419_; lean_object* v___x_420_; lean_object* v___y_422_; uint8_t v___x_437_; 
v_ref_417_ = lean_ctor_get(v_x_324_, 0);
lean_inc(v_ref_417_);
v_a_418_ = lean_ctor_get(v_x_324_, 1);
lean_inc_ref(v_a_418_);
v_a_419_ = lean_ctor_get(v_x_324_, 2);
lean_inc(v_a_419_);
lean_dec_ref_known(v_x_324_, 3);
v___x_420_ = lean_unsigned_to_nat(1024u);
v___x_437_ = lean_nat_dec_le(v___x_420_, v_prec_325_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; 
v___x_438_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_422_ = v___x_438_;
goto v___jp_421_;
}
else
{
lean_object* v___x_439_; 
v___x_439_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_422_ = v___x_439_;
goto v___jp_421_;
}
v___jp_421_:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_423_ = lean_box(1);
v___x_424_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__16));
v___x_425_ = l_Lean_Syntax_instRepr_repr(v_ref_417_, v___x_420_);
v___x_426_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_424_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
v___x_427_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v___x_423_);
v___x_428_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_a_418_, v___x_420_);
v___x_429_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_429_, 0, v___x_427_);
lean_ctor_set(v___x_429_, 1, v___x_428_);
v___x_430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_423_);
v___x_431_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_a_419_);
v___x_432_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_430_);
lean_ctor_set(v___x_432_, 1, v___x_431_);
lean_inc(v___y_422_);
v___x_433_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_433_, 0, v___y_422_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
v___x_434_ = 0;
v___x_435_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_435_, 0, v___x_433_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*1, v___x_434_);
v___x_436_ = l_Repr_addAppParen(v___x_435_, v_prec_325_);
return v___x_436_;
}
}
case 5:
{
lean_object* v_ref_440_; lean_object* v_a_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_465_; 
v_ref_440_ = lean_ctor_get(v_x_324_, 0);
v_a_441_ = lean_ctor_get(v_x_324_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v_x_324_);
if (v_isSharedCheck_465_ == 0)
{
v___x_443_ = v_x_324_;
v_isShared_444_ = v_isSharedCheck_465_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_a_441_);
lean_inc(v_ref_440_);
lean_dec(v_x_324_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_465_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___y_446_; lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = lean_unsigned_to_nat(1024u);
v___x_462_ = lean_nat_dec_le(v___x_461_, v_prec_325_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; 
v___x_463_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_446_ = v___x_463_;
goto v___jp_445_;
}
else
{
lean_object* v___x_464_; 
v___x_464_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_446_ = v___x_464_;
goto v___jp_445_;
}
v___jp_445_:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_452_; 
v___x_447_ = lean_box(1);
v___x_448_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__19));
v___x_449_ = lean_unsigned_to_nat(1024u);
v___x_450_ = l_Lean_Syntax_instRepr_repr(v_ref_440_, v___x_449_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 1, v___x_450_);
lean_ctor_set(v___x_443_, 0, v___x_448_);
v___x_452_ = v___x_443_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___x_450_);
v___x_452_ = v_reuseFailAlloc_460_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
lean_ctor_set(v___x_453_, 1, v___x_447_);
v___x_454_ = l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg(v_a_441_);
v___x_455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_453_);
lean_ctor_set(v___x_455_, 1, v___x_454_);
lean_inc(v___y_446_);
v___x_456_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_456_, 0, v___y_446_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = 0;
v___x_458_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*1, v___x_457_);
v___x_459_ = l_Repr_addAppParen(v___x_458_, v_prec_325_);
return v___x_459_;
}
}
}
}
case 6:
{
lean_object* v_ref_466_; lean_object* v_a_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_491_; 
v_ref_466_ = lean_ctor_get(v_x_324_, 0);
v_a_467_ = lean_ctor_get(v_x_324_, 1);
v_isSharedCheck_491_ = !lean_is_exclusive(v_x_324_);
if (v_isSharedCheck_491_ == 0)
{
v___x_469_ = v_x_324_;
v_isShared_470_ = v_isSharedCheck_491_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_a_467_);
lean_inc(v_ref_466_);
lean_dec(v_x_324_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_491_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___y_472_; lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_487_ = lean_unsigned_to_nat(1024u);
v___x_488_ = lean_nat_dec_le(v___x_487_, v_prec_325_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; 
v___x_489_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__3);
v___y_472_ = v___x_489_;
goto v___jp_471_;
}
else
{
lean_object* v___x_490_; 
v___x_490_ = lean_obj_once(&l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4, &l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4_once, _init_l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__4);
v___y_472_ = v___x_490_;
goto v___jp_471_;
}
v___jp_471_:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_473_ = lean_box(1);
v___x_474_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___closed__22));
v___x_475_ = lean_unsigned_to_nat(1024u);
v___x_476_ = l_Lean_Syntax_instRepr_repr(v_ref_466_, v___x_475_);
if (v_isShared_470_ == 0)
{
lean_ctor_set_tag(v___x_469_, 5);
lean_ctor_set(v___x_469_, 1, v___x_476_);
lean_ctor_set(v___x_469_, 0, v___x_474_);
v___x_478_ = v___x_469_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_474_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v___x_476_);
v___x_478_ = v_reuseFailAlloc_486_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_479_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___x_473_);
v___x_480_ = l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg(v_a_467_);
v___x_481_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_479_);
lean_ctor_set(v___x_481_, 1, v___x_480_);
lean_inc(v___y_472_);
v___x_482_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_482_, 0, v___y_472_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = 0;
v___x_484_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_484_, 0, v___x_482_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*1, v___x_483_);
v___x_485_ = l_Repr_addAppParen(v___x_484_, v_prec_325_);
return v___x_485_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__0___lam__0(lean_object* v___y_492_){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_unsigned_to_nat(0u);
v___x_494_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v___y_492_, v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr___boxed(lean_object* v_x_495_, lean_object* v_prec_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr(v_x_495_, v_prec_496_);
lean_dec(v_prec_496_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0_spec__1(lean_object* v_a_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = lean_nat_to_int(v_a_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0(lean_object* v_a_500_, lean_object* v_n_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___redArg(v_a_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0___boxed(lean_object* v_a_503_, lean_object* v_n_504_){
_start:
{
lean_object* v_res_505_; 
v_res_505_ = l_List_repr___at___00Lean_Elab_Tactic_RCases_instReprRCasesPatt_repr_spec__0(v_a_503_, v_n_504_);
lean_dec(v_n_504_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(lean_object* v_x_516_){
_start:
{
switch(lean_ptr_tag(v_x_516_))
{
case 1:
{
lean_object* v_a_517_; 
v_a_517_ = lean_ctor_get(v_x_516_, 1);
if (lean_obj_tag(v_a_517_) == 1)
{
lean_object* v_pre_518_; 
v_pre_518_ = lean_ctor_get(v_a_517_, 0);
if (lean_obj_tag(v_pre_518_) == 0)
{
lean_object* v_str_519_; lean_object* v___x_520_; uint8_t v___x_521_; 
v_str_519_ = lean_ctor_get(v_a_517_, 1);
v___x_520_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__0));
v___x_521_ = lean_string_dec_eq(v_str_519_, v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_522_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___closed__0));
v___x_523_ = lean_string_dec_eq(v_str_519_, v___x_522_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; 
lean_inc_ref(v_a_517_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v_a_517_);
return v___x_524_;
}
else
{
lean_object* v___x_525_; 
v___x_525_ = lean_box(0);
return v___x_525_;
}
}
else
{
lean_object* v___x_526_; 
v___x_526_ = lean_box(0);
return v___x_526_;
}
}
else
{
lean_object* v___x_527_; 
lean_inc_ref(v_a_517_);
v___x_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_527_, 0, v_a_517_);
return v___x_527_;
}
}
else
{
lean_object* v___x_528_; 
lean_inc(v_a_517_);
v___x_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_528_, 0, v_a_517_);
return v___x_528_;
}
}
case 0:
{
lean_object* v_a_529_; 
v_a_529_ = lean_ctor_get(v_x_516_, 1);
v_x_516_ = v_a_529_;
goto _start;
}
case 4:
{
lean_object* v_a_531_; 
v_a_531_ = lean_ctor_get(v_x_516_, 1);
v_x_516_ = v_a_531_;
goto _start;
}
case 6:
{
lean_object* v_a_533_; 
v_a_533_ = lean_ctor_get(v_x_516_, 1);
if (lean_obj_tag(v_a_533_) == 1)
{
lean_object* v_tail_534_; 
v_tail_534_ = lean_ctor_get(v_a_533_, 1);
if (lean_obj_tag(v_tail_534_) == 0)
{
lean_object* v_head_535_; 
v_head_535_ = lean_ctor_get(v_a_533_, 0);
v_x_516_ = v_head_535_;
goto _start;
}
else
{
lean_object* v___x_537_; 
v___x_537_ = lean_box(0);
return v___x_537_;
}
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_box(0);
return v___x_538_;
}
}
default: 
{
lean_object* v___x_539_; 
v___x_539_ = lean_box(0);
return v___x_539_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___boxed(lean_object* v_x_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v_x_540_);
lean_dec_ref(v_x_540_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_ref(lean_object* v_x_542_){
_start:
{
lean_object* v_ref_543_; 
v_ref_543_ = lean_ctor_get(v_x_542_, 0);
lean_inc(v_ref_543_);
return v_ref_543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_ref___boxed(lean_object* v_x_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_ref(v_x_544_);
lean_dec_ref(v_x_544_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(lean_object* v_x_546_){
_start:
{
switch(lean_ptr_tag(v_x_546_))
{
case 0:
{
lean_object* v_a_547_; 
v_a_547_ = lean_ctor_get(v_x_546_, 1);
lean_inc_ref(v_a_547_);
lean_dec_ref_known(v_x_546_, 2);
v_x_546_ = v_a_547_;
goto _start;
}
case 3:
{
lean_object* v_a_549_; lean_object* v___x_550_; lean_object* v_snd_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_560_; 
v_a_549_ = lean_ctor_get(v_x_546_, 1);
lean_inc_ref(v_a_549_);
lean_dec_ref_known(v_x_546_, 2);
v___x_550_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(v_a_549_);
v_snd_551_ = lean_ctor_get(v___x_550_, 1);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_550_);
if (v_isSharedCheck_560_ == 0)
{
lean_object* v_unused_561_; 
v_unused_561_ = lean_ctor_get(v___x_550_, 0);
lean_dec(v_unused_561_);
v___x_553_ = v___x_550_;
v_isShared_554_ = v_isSharedCheck_560_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_snd_551_);
lean_dec(v___x_550_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_560_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_558_; 
v___x_555_ = 1;
v___x_556_ = lean_box(v___x_555_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_556_);
v___x_558_ = v___x_553_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_snd_551_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
return v___x_558_;
}
}
}
case 5:
{
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_571_; 
v_a_562_ = lean_ctor_get(v_x_546_, 1);
v_isSharedCheck_571_ = !lean_is_exclusive(v_x_546_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; 
v_unused_572_ = lean_ctor_get(v_x_546_, 0);
lean_dec(v_unused_572_);
v___x_564_ = v_x_546_;
v_isShared_565_ = v_isSharedCheck_571_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v_x_546_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_571_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v___x_566_ = 0;
v___x_567_ = lean_box(v___x_566_);
if (v_isShared_565_ == 0)
{
lean_ctor_set_tag(v___x_564_, 0);
lean_ctor_set(v___x_564_, 0, v___x_567_);
v___x_569_ = v___x_564_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_a_562_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
default: 
{
uint8_t v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_573_ = 0;
v___x_574_ = lean_box(0);
v___x_575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_575_, 0, v_x_546_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___x_576_ = lean_box(v___x_573_);
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
lean_ctor_set(v___x_577_, 1, v___x_575_);
return v___x_577_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asAlts(lean_object* v_x_578_){
_start:
{
switch(lean_ptr_tag(v_x_578_))
{
case 0:
{
lean_object* v_a_579_; 
v_a_579_ = lean_ctor_get(v_x_578_, 1);
lean_inc_ref(v_a_579_);
lean_dec_ref_known(v_x_578_, 2);
v_x_578_ = v_a_579_;
goto _start;
}
case 6:
{
lean_object* v_a_581_; 
v_a_581_ = lean_ctor_get(v_x_578_, 1);
lean_inc(v_a_581_);
lean_dec_ref_known(v_x_578_, 2);
return v_a_581_;
}
default: 
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = lean_box(0);
v___x_583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_583_, 0, v_x_578_);
lean_ctor_set(v___x_583_, 1, v___x_582_);
return v___x_583_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f(lean_object* v_ref_584_, lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
if (!lean_is_scalar(v_x_586_))
{
lean_object* v_val_587_; lean_object* v___x_588_; 
v_val_587_ = lean_ctor_get(v_x_586_, 0);
lean_inc(v_val_587_);
v___x_588_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v___x_588_, 0, v_ref_584_);
lean_ctor_set(v___x_588_, 1, v_x_585_);
lean_ctor_set(v___x_588_, 2, v_val_587_);
return v___x_588_;
}
else
{
lean_dec(v_ref_584_);
return v_x_585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f___boxed(lean_object* v_ref_589_, lean_object* v_x_590_, lean_object* v_x_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f(v_ref_589_, v_x_590_, v_x_591_);
lean_dec(v_x_591_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_x27(lean_object* v_x_593_){
_start:
{
lean_object* v_ps_595_; 
if (lean_obj_tag(v_x_593_) == 1)
{
lean_object* v_tail_622_; 
v_tail_622_ = lean_ctor_get(v_x_593_, 1);
if (lean_obj_tag(v_tail_622_) == 0)
{
lean_object* v_head_623_; 
v_head_623_ = lean_ctor_get(v_x_593_, 0);
lean_inc(v_head_623_);
lean_dec_ref_known(v_x_593_, 2);
return v_head_623_;
}
else
{
v_ps_595_ = v_x_593_;
goto v___jp_594_;
}
}
else
{
v_ps_595_ = v_x_593_;
goto v___jp_594_;
}
v___jp_594_:
{
lean_object* v___x_596_; 
v___x_596_ = l_List_head_x3f___redArg(v_ps_595_);
if (!lean_is_scalar(v___x_596_))
{
lean_object* v_val_599_; 
v_val_599_ = lean_ctor_get(v___x_596_, 0);
lean_inc(v_val_599_);
lean_dec_ref_known(v___x_596_, 1);
switch(lean_obj_tag(v_val_599_))
{
case 2:
{
lean_object* v_ref_600_; lean_object* v___x_601_; 
v_ref_600_ = lean_ctor_get(v_val_599_, 0);
lean_inc(v_ref_600_);
lean_dec_ref_known(v_val_599_, 1);
v___x_601_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_601_, 0, v_ref_600_);
lean_ctor_set(v___x_601_, 1, v_ps_595_);
return v___x_601_;
}
case 4:
{
lean_object* v_ref_602_; lean_object* v___x_603_; 
v_ref_602_ = lean_ctor_get(v_val_599_, 0);
lean_inc(v_ref_602_);
lean_dec_ref_known(v_val_599_, 3);
v___x_603_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_603_, 0, v_ref_602_);
lean_ctor_set(v___x_603_, 1, v_ps_595_);
return v___x_603_;
}
case 5:
{
lean_object* v_ref_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_611_; 
v_ref_604_ = lean_ctor_get(v_val_599_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v_val_599_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; 
v_unused_612_ = lean_ctor_get(v_val_599_, 1);
lean_dec(v_unused_612_);
v___x_606_ = v_val_599_;
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_ref_604_);
lean_dec(v_val_599_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_609_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 1, v_ps_595_);
v___x_609_ = v___x_606_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_ref_604_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_ps_595_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
default: 
{
lean_object* v_ref_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_620_; 
v_ref_613_ = lean_ctor_get(v_val_599_, 0);
v_isSharedCheck_620_ = !lean_is_exclusive(v_val_599_);
if (v_isSharedCheck_620_ == 0)
{
lean_object* v_unused_621_; 
v_unused_621_ = lean_ctor_get(v_val_599_, 1);
lean_dec(v_unused_621_);
v___x_615_ = v_val_599_;
v_isShared_616_ = v_isSharedCheck_620_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_ref_613_);
lean_dec(v_val_599_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_620_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_618_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set_tag(v___x_615_, 5);
lean_ctor_set(v___x_615_, 1, v_ps_595_);
v___x_618_ = v___x_615_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_ref_613_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_ps_595_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
}
}
}
else
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_box(0);
v___x_598_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
lean_ctor_set(v___x_598_, 1, v_ps_595_);
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_x27(lean_object* v_ref_624_, lean_object* v_x_625_){
_start:
{
if (lean_obj_tag(v_x_625_) == 1)
{
lean_object* v_tail_626_; 
v_tail_626_ = lean_ctor_get(v_x_625_, 1);
if (lean_obj_tag(v_tail_626_) == 0)
{
lean_object* v_head_627_; 
lean_dec(v_ref_624_);
v_head_627_ = lean_ctor_get(v_x_625_, 0);
lean_inc(v_head_627_);
lean_dec_ref_known(v_x_625_, 2);
return v_head_627_;
}
else
{
lean_object* v___x_628_; 
v___x_628_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_628_, 0, v_ref_624_);
lean_ctor_set(v___x_628_, 1, v_x_625_);
return v___x_628_;
}
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_629_, 0, v_ref_624_);
lean_ctor_set(v___x_629_, 1, v_x_625_);
return v___x_629_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081Core(lean_object* v_x_630_){
_start:
{
if (!lean_is_scalar(v_x_630_))
{
lean_object* v_head_631_; lean_object* v_tail_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_652_; 
v_head_631_ = lean_ctor_get(v_x_630_, 0);
v_tail_632_ = lean_ctor_get(v_x_630_, 1);
v_isSharedCheck_652_ = !lean_is_exclusive(v_x_630_);
if (v_isSharedCheck_652_ == 0)
{
v___x_634_ = v_x_630_;
v_isShared_635_ = v_isSharedCheck_652_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_tail_632_);
lean_inc(v_head_631_);
lean_dec(v_x_630_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_652_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
if (lean_obj_tag(v_head_631_) == 5)
{
lean_object* v_a_641_; 
v_a_641_ = lean_ctor_get(v_head_631_, 1);
if (lean_obj_tag(v_a_641_) == 0)
{
if (lean_obj_tag(v_tail_632_) == 0)
{
lean_object* v_ref_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_650_; 
lean_del_object(v___x_634_);
v_ref_642_ = lean_ctor_get(v_head_631_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v_head_631_);
if (v_isSharedCheck_650_ == 0)
{
lean_object* v_unused_651_; 
v_unused_651_ = lean_ctor_get(v_head_631_, 1);
lean_dec(v_unused_651_);
v___x_644_ = v_head_631_;
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_ref_642_);
lean_dec(v_head_631_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_650_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v_tail_632_);
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_ref_642_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_tail_632_);
v___x_647_ = v_reuseFailAlloc_649_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_object* v___x_648_; 
v___x_648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set(v___x_648_, 1, v_tail_632_);
return v___x_648_;
}
}
}
else
{
goto v___jp_636_;
}
}
else
{
if (lean_obj_tag(v_tail_632_) == 0)
{
lean_inc(v_a_641_);
lean_dec_ref_known(v_head_631_, 2);
lean_del_object(v___x_634_);
return v_a_641_;
}
else
{
goto v___jp_636_;
}
}
}
else
{
goto v___jp_636_;
}
v___jp_636_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081Core(v_tail_632_);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v___x_637_);
v___x_639_ = v___x_634_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_head_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___x_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
else
{
return v_x_630_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081(lean_object* v_x_653_){
_start:
{
lean_object* v___y_655_; lean_object* v___y_656_; 
if (!lean_is_scalar(v_x_653_))
{
lean_object* v_head_660_; lean_object* v_tail_661_; lean_object* v___x_662_; lean_object* v_ps_664_; 
v_head_660_ = lean_ctor_get(v_x_653_, 0);
v_tail_661_ = lean_ctor_get(v_x_653_, 1);
v___x_662_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited));
if (lean_obj_tag(v_head_660_) == 1)
{
if (lean_obj_tag(v_tail_661_) == 0)
{
lean_inc_ref(v_head_660_);
lean_dec_ref_known(v_x_653_, 2);
return v_head_660_;
}
else
{
v_ps_664_ = v_x_653_;
goto v___jp_663_;
}
}
else
{
v_ps_664_ = v_x_653_;
goto v___jp_663_;
}
v___jp_663_:
{
lean_object* v___x_665_; lean_object* v_ref_666_; 
v___x_665_ = l_List_head_x21___redArg(v___x_662_, v_ps_664_);
v_ref_666_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_ref_666_);
lean_dec(v___x_665_);
v___y_655_ = v_ps_664_;
v___y_656_ = v_ref_666_;
goto v___jp_654_;
}
}
else
{
lean_object* v___x_659_; 
v___x_659_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
return v___x_659_;
}
v___jp_654_:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081Core(v___y_655_);
v___x_658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_658_, 0, v___y_656_);
lean_ctor_set(v___x_658_, 1, v___x_657_);
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081Core(lean_object* v_x_667_){
_start:
{
if (!lean_is_scalar(v_x_667_))
{
lean_object* v_head_669_; lean_object* v_tail_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_683_; 
v_head_669_ = lean_ctor_get(v_x_667_, 0);
v_tail_670_ = lean_ctor_get(v_x_667_, 1);
v_isSharedCheck_683_ = !lean_is_exclusive(v_x_667_);
if (v_isSharedCheck_683_ == 0)
{
v___x_672_ = v_x_667_;
v_isShared_673_ = v_isSharedCheck_683_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_tail_670_);
lean_inc(v_head_669_);
lean_dec(v_x_667_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_683_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
if (lean_obj_tag(v_head_669_) == 1)
{
lean_object* v_head_680_; 
v_head_680_ = lean_ctor_get(v_head_669_, 0);
if (lean_obj_tag(v_head_680_) == 6)
{
lean_object* v_tail_681_; 
v_tail_681_ = lean_ctor_get(v_head_669_, 1);
if (lean_obj_tag(v_tail_681_) == 0)
{
if (lean_obj_tag(v_tail_670_) == 0)
{
lean_object* v_a_682_; 
lean_inc_ref(v_head_680_);
lean_dec_ref_known(v_head_669_, 2);
lean_del_object(v___x_672_);
v_a_682_ = lean_ctor_get(v_head_680_, 1);
lean_inc(v_a_682_);
lean_dec_ref_known(v_head_680_, 2);
return v_a_682_;
}
else
{
goto v___jp_674_;
}
}
else
{
goto v___jp_674_;
}
}
else
{
goto v___jp_674_;
}
}
else
{
goto v___jp_674_;
}
v___jp_674_:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_678_; 
v___x_675_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_tuple_u2081(v_head_669_);
v___x_676_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081Core(v_tail_670_);
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___x_676_);
lean_ctor_set(v___x_672_, 0, v___x_675_);
v___x_678_ = v___x_672_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_675_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v___x_676_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
else
{
lean_object* v___x_668_; 
v___x_668_ = lean_box(0);
return v___x_668_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081(lean_object* v_ref_684_, lean_object* v_x_685_){
_start:
{
lean_object* v_ps_687_; 
if (lean_obj_tag(v_x_685_) == 1)
{
lean_object* v_head_690_; 
v_head_690_ = lean_ctor_get(v_x_685_, 0);
if (!lean_is_scalar(v_head_690_))
{
lean_object* v_head_702_; 
v_head_702_ = lean_ctor_get(v_head_690_, 0);
lean_inc(v_head_702_);
if (lean_obj_tag(v_head_702_) == 6)
{
lean_object* v_tail_703_; 
v_tail_703_ = lean_ctor_get(v_head_690_, 1);
if (lean_obj_tag(v_tail_703_) == 0)
{
lean_object* v_tail_704_; 
v_tail_704_ = lean_ctor_get(v_x_685_, 1);
if (lean_obj_tag(v_tail_704_) == 0)
{
lean_object* v_ref_705_; lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_713_; 
lean_dec_ref_known(v_x_685_, 2);
lean_dec(v_ref_684_);
v_ref_705_ = lean_ctor_get(v_head_702_, 0);
v_a_706_ = lean_ctor_get(v_head_702_, 1);
v_isSharedCheck_713_ = !lean_is_exclusive(v_head_702_);
if (v_isSharedCheck_713_ == 0)
{
v___x_708_ = v_head_702_;
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_inc(v_ref_705_);
lean_dec(v_head_702_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set_tag(v___x_708_, 5);
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_ref_705_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_a_706_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
else
{
lean_dec_ref_known(v_head_702_, 2);
v_ps_687_ = v_x_685_;
goto v___jp_686_;
}
}
else
{
lean_dec_ref_known(v_head_702_, 2);
v_ps_687_ = v_x_685_;
goto v___jp_686_;
}
}
else
{
lean_dec(v_head_702_);
v_ps_687_ = v_x_685_;
goto v___jp_686_;
}
}
else
{
lean_object* v_tail_691_; 
v_tail_691_ = lean_ctor_get(v_x_685_, 1);
if (lean_obj_tag(v_tail_691_) == 0)
{
lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_699_; 
lean_inc(v_head_690_);
lean_dec(v_ref_684_);
v_isSharedCheck_699_ = !lean_is_exclusive(v_x_685_);
if (v_isSharedCheck_699_ == 0)
{
lean_object* v_unused_700_; lean_object* v_unused_701_; 
v_unused_700_ = lean_ctor_get(v_x_685_, 1);
lean_dec(v_unused_700_);
v_unused_701_ = lean_ctor_get(v_x_685_, 0);
lean_dec(v_unused_701_);
v___x_693_ = v_x_685_;
v_isShared_694_ = v_isSharedCheck_699_;
goto v_resetjp_692_;
}
else
{
lean_dec(v_x_685_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_699_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = lean_box(0);
if (v_isShared_694_ == 0)
{
lean_ctor_set_tag(v___x_693_, 5);
lean_ctor_set(v___x_693_, 1, v_head_690_);
lean_ctor_set(v___x_693_, 0, v___x_695_);
v___x_697_ = v___x_693_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_head_690_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
else
{
v_ps_687_ = v_x_685_;
goto v___jp_686_;
}
}
}
else
{
v_ps_687_ = v_x_685_;
goto v___jp_686_;
}
v___jp_686_:
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_u2081Core(v_ps_687_);
v___x_689_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_x27(v_ref_684_, v___x_688_);
return v___x_689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove(lean_object* v_tgt_714_, lean_object* v_p_715_, lean_object* v_m_716_){
_start:
{
uint8_t v___x_717_; 
v___x_717_ = lean_nat_dec_lt(v_tgt_714_, v_p_715_);
if (v___x_717_ == 0)
{
return v_m_716_;
}
else
{
lean_object* v___x_718_; 
v___x_718_ = l_Lean_MessageData_paren(v_m_716_);
return v___x_718_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove___boxed(lean_object* v_tgt_719_, lean_object* v_p_720_, lean_object* v_m_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove(v_tgt_719_, v_p_720_, v_m_721_);
lean_dec(v_p_720_);
lean_dec(v_tgt_719_);
return v_res_722_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4(void){
_start:
{
lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_729_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__3));
v___x_730_ = l_Lean_stringToMessageData(v___x_729_);
return v___x_730_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__5));
v___x_733_ = l_Lean_stringToMessageData(v___x_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__1(lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
if (!lean_is_scalar(v_a_743_))
{
lean_object* v_head_746_; lean_object* v_tail_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_757_; 
v_head_746_ = lean_ctor_get(v_a_743_, 0);
v_tail_747_ = lean_ctor_get(v_a_743_, 1);
v_isSharedCheck_757_ = !lean_is_exclusive(v_a_743_);
if (v_isSharedCheck_757_ == 0)
{
v___x_749_ = v_a_743_;
v_isShared_750_ = v_isSharedCheck_757_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_tail_747_);
lean_inc(v_head_746_);
lean_dec(v_a_743_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_757_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_751_ = lean_unsigned_to_nat(2u);
v___x_752_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(v___x_751_, v_head_746_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v_a_744_);
lean_ctor_set(v___x_749_, 0, v___x_752_);
v___x_754_ = v___x_749_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_a_744_);
v___x_754_ = v_reuseFailAlloc_756_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
v_a_743_ = v_tail_747_;
v_a_744_ = v___x_754_;
goto _start;
}
}
}
else
{
lean_object* v___x_745_; 
v___x_745_ = l_List_reverse___redArg(v_a_744_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
switch(lean_ptr_tag(v_a_764_))
{
case 0:
{
lean_object* v_a_765_; 
v_a_765_ = lean_ctor_get(v_a_764_, 1);
lean_inc_ref(v_a_765_);
lean_dec_ref_known(v_a_764_, 2);
v_a_764_ = v_a_765_;
goto _start;
}
case 1:
{
lean_object* v_a_767_; lean_object* v___x_768_; 
v_a_767_ = lean_ctor_get(v_a_764_, 1);
lean_inc(v_a_767_);
lean_dec_ref_known(v_a_764_, 2);
v___x_768_ = l_Lean_MessageData_ofName(v_a_767_);
return v___x_768_;
}
case 2:
{
lean_object* v___x_769_; 
lean_dec_ref_known(v_a_764_, 1);
v___x_769_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__2));
return v___x_769_;
}
case 3:
{
lean_object* v_a_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_780_; 
v_a_770_ = lean_ctor_get(v_a_764_, 1);
v_isSharedCheck_780_ = !lean_is_exclusive(v_a_764_);
if (v_isSharedCheck_780_ == 0)
{
lean_object* v_unused_781_; 
v_unused_781_ = lean_ctor_get(v_a_764_, 0);
lean_dec(v_unused_781_);
v___x_772_ = v_a_764_;
v_isShared_773_ = v_isSharedCheck_780_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_a_770_);
lean_dec(v_a_764_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_780_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_774_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__4);
v___x_775_ = lean_unsigned_to_nat(2u);
v___x_776_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(v___x_775_, v_a_770_);
if (v_isShared_773_ == 0)
{
lean_ctor_set_tag(v___x_772_, 8);
lean_ctor_set(v___x_772_, 1, v___x_776_);
lean_ctor_set(v___x_772_, 0, v___x_774_);
v___x_778_ = v___x_772_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_774_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v___x_776_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
case 4:
{
lean_object* v_a_782_; lean_object* v_a_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v_a_782_ = lean_ctor_get(v_a_764_, 1);
lean_inc_ref(v_a_782_);
v_a_783_ = lean_ctor_get(v_a_764_, 2);
lean_inc(v_a_783_);
lean_dec_ref_known(v_a_764_, 3);
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_unsigned_to_nat(1u);
v___x_786_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(v___x_785_, v_a_782_);
v___x_787_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__6);
v___x_788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_788_, 0, v___x_786_);
lean_ctor_set(v___x_788_, 1, v___x_787_);
v___x_789_ = l_Lean_MessageData_ofSyntax(v_a_783_);
v___x_790_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_790_, 0, v___x_788_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove(v___x_784_, v_a_763_, v___x_790_);
return v___x_791_;
}
case 5:
{
lean_object* v_a_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v_a_792_ = lean_ctor_get(v_a_764_, 1);
lean_inc(v_a_792_);
lean_dec_ref_known(v_a_764_, 2);
v___x_793_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__7));
v___x_794_ = lean_box(0);
v___x_795_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__0(v_a_792_, v___x_794_);
v___x_796_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__10));
v___x_797_ = l_Lean_MessageData_joinSep(v___x_795_, v___x_796_);
v___x_798_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__11));
v___x_799_ = l_Lean_MessageData_bracket(v___x_793_, v___x_797_, v___x_798_);
return v___x_799_;
}
case 6:
{
lean_object* v_a_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_a_800_ = lean_ctor_get(v_a_764_, 1);
lean_inc(v_a_800_);
lean_dec_ref_known(v_a_764_, 2);
v___x_801_ = lean_unsigned_to_nat(1u);
v___x_802_ = lean_box(0);
v___x_803_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__1(v_a_800_, v___x_802_);
v___x_804_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__14));
v___x_805_ = l_Lean_MessageData_joinSep(v___x_803_, v___x_804_);
v___x_806_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_parenAbove(v___x_801_, v_a_763_, v___x_805_);
return v___x_806_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt_spec__0(lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
if (!lean_is_scalar(v_a_807_))
{
lean_object* v_head_810_; lean_object* v_tail_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_821_; 
v_head_810_ = lean_ctor_get(v_a_807_, 0);
v_tail_811_ = lean_ctor_get(v_a_807_, 1);
v_isSharedCheck_821_ = !lean_is_exclusive(v_a_807_);
if (v_isSharedCheck_821_ == 0)
{
v___x_813_ = v_a_807_;
v_isShared_814_ = v_isSharedCheck_821_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_tail_811_);
lean_inc(v_head_810_);
lean_dec(v_a_807_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_821_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_815_ = lean_unsigned_to_nat(0u);
v___x_816_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(v___x_815_, v_head_810_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 1, v_a_808_);
lean_ctor_set(v___x_813_, 0, v___x_816_);
v___x_818_ = v___x_813_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_816_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_a_808_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
v_a_807_ = v_tail_811_;
v_a_808_ = v___x_818_;
goto _start;
}
}
}
else
{
lean_object* v___x_809_; 
v___x_809_ = l_List_reverse___redArg(v_a_808_);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___boxed(lean_object* v_a_822_, lean_object* v_a_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt(v_a_822_, v_a_823_);
lean_dec(v_a_822_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(lean_object* v_ref_833_, lean_object* v_info_834_, uint8_t v_explicit_835_, lean_object* v_idx_836_, lean_object* v_ps_837_){
_start:
{
lean_object* v___y_839_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___x_871_; uint8_t v___x_890_; 
v___x_871_ = lean_array_get_size(v_info_834_);
v___x_890_ = lean_nat_dec_lt(v_idx_836_, v___x_871_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; 
lean_dec(v_ps_837_);
lean_dec(v_ref_833_);
v___x_891_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__1));
return v___x_891_;
}
else
{
if (v_explicit_835_ == 0)
{
lean_object* v___x_892_; uint8_t v_binderInfo_893_; uint8_t v___x_894_; uint8_t v___x_895_; 
v___x_892_ = lean_array_fget_borrowed(v_info_834_, v_idx_836_);
v_binderInfo_893_ = lean_ctor_get_uint8(v___x_892_, sizeof(void*)*1);
v___x_894_ = 0;
v___x_895_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_893_, v___x_894_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v_fst_899_; lean_object* v_snd_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_911_; 
v___x_896_ = lean_unsigned_to_nat(1u);
v___x_897_ = lean_nat_add(v_idx_836_, v___x_896_);
v___x_898_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v_ref_833_, v_info_834_, v_explicit_835_, v___x_897_, v_ps_837_);
lean_dec(v___x_897_);
v_fst_899_ = lean_ctor_get(v___x_898_, 0);
v_snd_900_ = lean_ctor_get(v___x_898_, 1);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_911_ == 0)
{
v___x_902_ = v___x_898_;
v_isShared_903_ = v_isSharedCheck_911_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_snd_900_);
lean_inc(v_fst_899_);
lean_dec(v___x_898_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_911_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
v___x_904_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
v___x_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v_fst_899_);
v___x_906_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
v___x_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v_snd_900_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 1, v___x_907_);
lean_ctor_set(v___x_902_, 0, v___x_905_);
v___x_909_ = v___x_902_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v___x_907_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
else
{
goto v___jp_872_;
}
}
else
{
goto v___jp_872_;
}
}
v___jp_838_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_840_ = lean_box(0);
v___x_841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_841_, 0, v___y_839_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v_ps_837_);
return v___x_842_;
}
v___jp_843_:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_848_, 0, v___y_847_);
lean_ctor_set(v___x_848_, 1, v___y_846_);
v___x_849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_849_, 0, v___y_845_);
lean_ctor_set(v___x_849_, 1, v___y_844_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
return v___x_850_;
}
v___jp_851_:
{
lean_object* v___x_855_; lean_object* v_fst_856_; lean_object* v_snd_857_; lean_object* v___x_858_; 
v___x_855_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v_ref_833_, v_info_834_, v_explicit_835_, v___y_852_, v___y_854_);
lean_dec(v___y_852_);
v_fst_856_ = lean_ctor_get(v___x_855_, 0);
lean_inc(v_fst_856_);
v_snd_857_ = lean_ctor_get(v___x_855_, 1);
lean_inc(v_snd_857_);
lean_dec_ref(v___x_855_);
v___x_858_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v___y_853_);
if (!lean_is_scalar(v___x_858_))
{
lean_object* v_val_860_; 
v_val_860_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_val_860_);
lean_dec_ref_known(v___x_858_, 1);
v___y_844_ = v_snd_857_;
v___y_845_ = v___y_853_;
v___y_846_ = v_fst_856_;
v___y_847_ = v_val_860_;
goto v___jp_843_;
}
else
{
lean_object* v___x_859_; 
v___x_859_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
v___y_844_ = v_snd_857_;
v___y_845_ = v___y_853_;
v___y_846_ = v_fst_856_;
v___y_847_ = v___x_859_;
goto v___jp_843_;
}
}
v___jp_861_:
{
if (!lean_is_scalar(v_ps_837_))
{
lean_object* v_tail_864_; 
v_tail_864_ = lean_ctor_get(v_ps_837_, 1);
lean_inc(v_tail_864_);
lean_dec_ref_known(v_ps_837_, 2);
v___y_852_ = v___y_862_;
v___y_853_ = v___y_863_;
v___y_854_ = v_tail_864_;
goto v___jp_851_;
}
else
{
v___y_852_ = v___y_862_;
v___y_853_ = v___y_863_;
v___y_854_ = v_ps_837_;
goto v___jp_851_;
}
}
v___jp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_868_ = lean_box(0);
v___x_869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_869_, 0, v___y_867_);
lean_ctor_set(v___x_869_, 1, v___x_868_);
lean_inc(v___y_866_);
v___x_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_870_, 0, v___y_866_);
lean_ctor_set(v___x_870_, 1, v___x_869_);
return v___x_870_;
}
v___jp_872_:
{
lean_object* v___x_873_; lean_object* v___x_874_; uint8_t v___x_875_; 
v___x_873_ = lean_unsigned_to_nat(1u);
v___x_874_ = lean_nat_add(v_idx_836_, v___x_873_);
v___x_875_ = lean_nat_dec_lt(v___x_874_, v___x_871_);
if (v___x_875_ == 0)
{
lean_dec(v___x_874_);
if (!lean_is_scalar(v_ps_837_))
{
lean_object* v_tail_880_; 
v_tail_880_ = lean_ctor_get(v_ps_837_, 1);
if (lean_obj_tag(v_tail_880_) == 0)
{
lean_object* v_head_881_; lean_object* v___x_882_; 
lean_dec(v_ref_833_);
v_head_881_ = lean_ctor_get(v_ps_837_, 0);
v___x_882_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v_head_881_);
if (!lean_is_scalar(v___x_882_))
{
lean_object* v_val_884_; 
v_val_884_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_val_884_);
lean_dec_ref_known(v___x_882_, 1);
v___y_839_ = v_val_884_;
goto v___jp_838_;
}
else
{
lean_object* v___x_883_; 
v___x_883_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
v___y_839_ = v___x_883_;
goto v___jp_838_;
}
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__0));
lean_inc(v_ref_833_);
v___x_886_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_886_, 0, v_ref_833_);
lean_ctor_set(v___x_886_, 1, v_ps_837_);
if (v_explicit_835_ == 0)
{
lean_dec(v_ref_833_);
v___y_866_ = v___x_885_;
v___y_867_ = v___x_886_;
goto v___jp_865_;
}
else
{
lean_object* v___x_887_; 
v___x_887_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_887_, 0, v_ref_833_);
lean_ctor_set(v___x_887_, 1, v___x_886_);
v___y_866_ = v___x_885_;
v___y_867_ = v___x_887_;
goto v___jp_865_;
}
}
}
else
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
lean_dec(v_ref_833_);
v___x_876_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___closed__0));
v___x_877_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
v___x_878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v_ps_837_);
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_876_);
lean_ctor_set(v___x_879_, 1, v___x_878_);
return v___x_879_;
}
}
else
{
if (!lean_is_scalar(v_ps_837_))
{
lean_object* v_head_889_; 
v_head_889_ = lean_ctor_get(v_ps_837_, 0);
lean_inc(v_head_889_);
v___y_862_ = v___x_874_;
v___y_863_ = v_head_889_;
goto v___jp_861_;
}
else
{
lean_object* v___x_888_; 
v___x_888_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
v___y_862_ = v___x_874_;
v___y_863_ = v___x_888_;
goto v___jp_861_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor___boxed(lean_object* v_ref_912_, lean_object* v_info_913_, lean_object* v_explicit_914_, lean_object* v_idx_915_, lean_object* v_ps_916_){
_start:
{
uint8_t v_explicit_boxed_917_; lean_object* v_res_918_; 
v_explicit_boxed_917_ = lean_unbox(v_explicit_914_);
v_res_918_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v_ref_912_, v_info_913_, v_explicit_boxed_917_, v_idx_915_, v_ps_916_);
lean_dec(v_idx_915_);
lean_dec_ref(v_info_913_);
return v_res_918_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_919_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_920_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
return v___x_921_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_922_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_924_, 0, v___x_923_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
lean_ctor_set(v___x_924_, 2, v___x_923_);
lean_ctor_set(v___x_924_, 3, v___x_923_);
lean_ctor_set(v___x_924_, 4, v___x_922_);
lean_ctor_set(v___x_924_, 5, v___x_922_);
lean_ctor_set(v___x_924_, 6, v___x_922_);
lean_ctor_set(v___x_924_, 7, v___x_922_);
lean_ctor_set(v___x_924_, 8, v___x_922_);
lean_ctor_set(v___x_924_, 9, v___x_922_);
lean_ctor_set(v___x_924_, 10, v___x_922_);
return v___x_924_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_925_ = lean_unsigned_to_nat(32u);
v___x_926_ = lean_mk_empty_array_with_capacity(v___x_925_);
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
return v___x_927_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_928_ = ((size_t)5ULL);
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = lean_unsigned_to_nat(32u);
v___x_931_ = lean_mk_empty_array_with_capacity(v___x_930_);
v___x_932_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__3);
v___x_933_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v___x_931_);
lean_ctor_set(v___x_933_, 2, v___x_929_);
lean_ctor_set(v___x_933_, 3, v___x_929_);
lean_ctor_set_usize(v___x_933_, 4, v___x_928_);
return v___x_933_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_934_ = lean_box(1);
v___x_935_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_936_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_937_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
lean_ctor_set(v___x_937_, 1, v___x_935_);
lean_ctor_set(v___x_937_, 2, v___x_934_);
return v___x_937_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__6));
v___x_940_ = l_Lean_stringToMessageData(v___x_939_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__8));
v___x_943_ = l_Lean_stringToMessageData(v___x_942_);
return v___x_943_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__10));
v___x_946_ = l_Lean_stringToMessageData(v___x_945_);
return v___x_946_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__12));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__14));
v___x_952_ = l_Lean_stringToMessageData(v___x_951_);
return v___x_952_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__16));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__18));
v___x_958_ = l_Lean_stringToMessageData(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__20));
v___x_961_ = l_Lean_stringToMessageData(v___x_960_);
return v___x_961_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__22));
v___x_964_ = l_Lean_stringToMessageData(v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__24));
v___x_967_ = l_Lean_stringToMessageData(v___x_966_);
return v___x_967_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27(void){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__26));
v___x_970_ = l_Lean_stringToMessageData(v___x_969_);
return v___x_970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_971_, lean_object* v_declHint_972_, lean_object* v___y_973_){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v_env_977_; uint8_t v___x_978_; 
v___x_975_ = lean_box(0);
v___x_976_ = lean_st_ref_get(v___y_973_);
v_env_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc_ref(v_env_977_);
lean_dec(v___x_976_);
v___x_978_ = l_Lean_Name_isAnonymous(v_declHint_972_);
if (v___x_978_ == 0)
{
uint8_t v_isExporting_979_; 
v_isExporting_979_ = lean_ctor_get_uint8(v_env_977_, sizeof(void*)*13);
if (v_isExporting_979_ == 0)
{
uint8_t v_tag_980_; 
lean_dec_ref(v_env_977_);
lean_dec(v_declHint_972_);
v_tag_980_ = 0;
struct lean_results_1 _res = {v_msg_971_, v_tag_980_};
return _res;
}
else
{
lean_object* v___x_981_; uint8_t v___x_982_; 
lean_inc_ref(v_env_977_);
v___x_981_ = l_Lean_Environment_setExporting(v_env_977_, v___x_978_);
v___x_982_ = l_Lean_Environment_contains(v___x_981_, v_declHint_972_, v_isExporting_979_);
if (v___x_982_ == 0)
{
uint8_t v_tag_983_; 
lean_dec_ref(v___x_981_);
lean_dec_ref(v_env_977_);
lean_dec(v_declHint_972_);
v_tag_983_ = 0;
struct lean_results_1 _res = {v_msg_971_, v_tag_983_};
return _res;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v_c_989_; lean_object* v___x_990_; 
v___x_984_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__2);
v___x_985_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__5);
v___x_986_ = l_Lean_Options_empty;
lean_inc_ref(v___x_981_);
v___x_987_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_987_, 0, v___x_981_);
lean_ctor_set(v___x_987_, 1, v___x_984_);
lean_ctor_set(v___x_987_, 2, v___x_985_);
lean_ctor_set(v___x_987_, 3, v___x_986_);
lean_inc(v_declHint_972_);
v___x_988_ = l_Lean_MessageData_ofConstName(v_declHint_972_, v___x_978_);
v_c_989_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_989_, 0, v___x_987_);
lean_ctor_set(v_c_989_, 1, v___x_988_);
v___x_990_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_981_, v_declHint_972_);
lean_dec_ref(v___x_981_);
if (!lean_is_scalar(v___x_990_))
{
lean_object* v_val_998_; lean_object* v___x_999_; lean_object* v_modules_1000_; lean_object* v_moduleNames_1001_; lean_object* v_mod_1002_; uint8_t v___x_1015_; 
v_val_998_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v___x_990_, 1);
v___x_999_ = l_Lean_Environment_header(v_env_977_);
lean_dec_ref(v_env_977_);
v_modules_1000_ = lean_ctor_get(v___x_999_, 3);
lean_inc_ref(v_modules_1000_);
v_moduleNames_1001_ = lean_ctor_get(v___x_999_, 4);
lean_inc_ref(v_moduleNames_1001_);
lean_dec_ref(v___x_999_);
v_mod_1002_ = lean_array_get(v___x_975_, v_moduleNames_1001_, v_val_998_);
lean_dec_ref(v_moduleNames_1001_);
v___x_1015_ = l_Lean_isPrivateName(v_declHint_972_);
lean_dec(v_declHint_972_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; uint8_t v___x_1017_; 
v___x_1016_ = lean_array_get_size(v_modules_1000_);
v___x_1017_ = lean_nat_dec_lt(v_val_998_, v___x_1016_);
if (v___x_1017_ == 0)
{
lean_dec_ref(v_modules_1000_);
lean_dec(v_val_998_);
goto v___jp_1003_;
}
else
{
lean_object* v___x_1018_; lean_object* v_toImport_1019_; uint8_t v_isExported_1020_; 
v___x_1018_ = lean_array_fget(v_modules_1000_, v_val_998_);
lean_dec(v_val_998_);
lean_dec_ref(v_modules_1000_);
v_toImport_1019_ = lean_ctor_get(v___x_1018_, 0);
lean_inc_ref(v_toImport_1019_);
lean_dec(v___x_1018_);
v_isExported_1020_ = lean_ctor_get_uint8(v_toImport_1019_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1019_);
if (v_isExported_1020_ == 0)
{
goto v___jp_1003_;
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v_tag_1034_; 
v___x_1021_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__17);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
lean_ctor_set(v___x_1022_, 1, v_c_989_);
v___x_1023_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__19);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1022_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = l_Lean_MessageData_ofName(v_mod_1002_);
lean_inc_ref(v___x_1025_);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__21);
v___x_1028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1026_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
v___x_1029_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v___x_1025_);
v___x_1030_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__23);
v___x_1031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1029_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
v___x_1032_ = l_Lean_MessageData_note(v___x_1031_);
v___x_1033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1033_, 0, v_msg_971_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
}
}
else
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; uint8_t v_tag_1045_; 
lean_dec_ref(v_modules_1000_);
lean_dec(v_val_998_);
v___x_1035_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_1036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set(v___x_1036_, 1, v_c_989_);
v___x_1037_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__25);
v___x_1038_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1036_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = l_Lean_MessageData_ofName(v_mod_1002_);
v___x_1040_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1038_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
v___x_1041_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__27);
v___x_1042_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = l_Lean_MessageData_note(v___x_1042_);
v___x_1044_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1044_, 0, v_msg_971_);
lean_ctor_set(v___x_1044_, 1, v___x_1043_);
v_tag_1045_ = 0;
struct lean_results_1 _res = {v___x_1044_, v_tag_1045_};
return _res;
}
v___jp_1003_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v_tag_1014_; 
v___x_1004_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__11);
v___x_1005_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
lean_ctor_set(v___x_1005_, 1, v_c_989_);
v___x_1006_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__13);
v___x_1007_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1005_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
v___x_1008_ = l_Lean_MessageData_ofName(v_mod_1002_);
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1007_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__15);
v___x_1011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = l_Lean_MessageData_note(v___x_1011_);
v___x_1013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_msg_971_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
else
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; uint8_t v_tag_997_; 
lean_dec_ref(v_env_977_);
lean_dec(v_declHint_972_);
v___x_991_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v_c_989_);
v___x_993_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___closed__9);
v___x_994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = l_Lean_MessageData_note(v___x_994_);
v___x_996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_996_, 0, v_msg_971_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v_tag_997_ = 0;
struct lean_results_1 _res = {v___x_996_, v_tag_997_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1046_; 
lean_dec_ref(v_env_977_);
lean_dec(v_declHint_972_);
v_tag_1046_ = 0;
struct lean_results_1 _res = {v_msg_971_, v_tag_1046_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_1047_, lean_object* v_declHint_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_res_1051_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_1047_, v_declHint_1048_, v___y_1049_);
v_res_1051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1051_, 0, _res.v0);
}
lean_dec(v___y_1049_);
return v_res_1051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5(lean_object* v_msg_1052_, lean_object* v_declHint_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v___y_1059_; uint8_t v___y_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v_tag_1063_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_1052_, v_declHint_1053_, v___y_1057_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
v___x_1061_ = l_Lean_unknownIdentifierMessageTag;
v___x_1062_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
lean_ctor_set(v___x_1062_, 1, v___y_1059_);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___x_1062_, v_tag_1063_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5___boxed(lean_object* v_msg_1064_, lean_object* v_declHint_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5(v_msg_1064_, v_declHint_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
return v_res_1071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(lean_object* v_msgData_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v_env_1079_; uint8_t v___x_1080_; lean_object* v_env_1081_; lean_object* v___x_1082_; lean_object* v_toCold_1083_; lean_object* v_mctx_1084_; lean_object* v_lctx_1085_; lean_object* v_options_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v_tag_1089_; 
v___x_1078_ = lean_st_ref_get(v___y_1076_);
v_env_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc_ref(v_env_1079_);
lean_dec(v___x_1078_);
v___x_1080_ = 0;
v_env_1081_ = l_Lean_Environment_setRecordingDeps(v_env_1079_, v___x_1080_);
v___x_1082_ = lean_st_ref_get(v___y_1074_);
v_toCold_1083_ = lean_ctor_get(v___y_1075_, 0);
v_mctx_1084_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_ref(v_mctx_1084_);
lean_dec(v___x_1082_);
v_lctx_1085_ = lean_ctor_get(v___y_1073_, 2);
v_options_1086_ = lean_ctor_get(v_toCold_1083_, 2);
lean_inc_ref(v_options_1086_);
lean_inc_ref(v_lctx_1085_);
v___x_1087_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1087_, 0, v_env_1081_);
lean_ctor_set(v___x_1087_, 1, v_mctx_1084_);
lean_ctor_set(v___x_1087_, 2, v_lctx_1085_);
lean_ctor_set(v___x_1087_, 3, v_options_1086_);
v___x_1088_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
lean_ctor_set(v___x_1088_, 1, v_msgData_1072_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1088_, v_tag_1089_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9___boxed(lean_object* v_msgData_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(v_msgData_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(lean_object* v_msg_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_ref_1103_; lean_object* v___y_1104_; uint8_t v___y_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v_ref_1103_ = lean_ctor_get(v___y_1100_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(v_msg_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
lean_inc(v_ref_1103_);
v___x_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1106_, 0, v_ref_1103_);
lean_ctor_set(v___x_1106_, 1, v___y_1104_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_msg_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(v_msg_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
return v_res_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v_ref_1115_, lean_object* v_msg_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_toCold_1122_; lean_object* v_currRecDepth_1123_; lean_object* v_ref_1124_; uint16_t v_optionFlags_1125_; uint8_t v_suppressElabErrors_1126_; uint8_t v_checkDeprecated_1127_; uint8_t v_isRecordingDeps_1128_; lean_object* v_ref_1129_; lean_object* v___x_1130_; lean_object* v___y_1131_; uint8_t v___y_1132_; 
v_toCold_1122_ = lean_ctor_get(v___y_1119_, 0);
v_currRecDepth_1123_ = lean_ctor_get(v___y_1119_, 1);
v_ref_1124_ = lean_ctor_get(v___y_1119_, 2);
v_optionFlags_1125_ = lean_ctor_get_uint16(v___y_1119_, sizeof(void*)*3);
v_suppressElabErrors_1126_ = lean_ctor_get_uint8(v___y_1119_, sizeof(void*)*3 + 2);
v_checkDeprecated_1127_ = lean_ctor_get_uint8(v___y_1119_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1128_ = lean_ctor_get_uint8(v___y_1119_, sizeof(void*)*3 + 4);
v_ref_1129_ = l_Lean_replaceRef(v_ref_1115_, v_ref_1124_);
lean_inc(v_currRecDepth_1123_);
lean_inc_ref(v_toCold_1122_);
v___x_1130_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1130_, 0, v_toCold_1122_);
lean_ctor_set(v___x_1130_, 1, v_currRecDepth_1123_);
lean_ctor_set(v___x_1130_, 2, v_ref_1129_);
lean_ctor_set_uint16(v___x_1130_, sizeof(void*)*3, v_optionFlags_1125_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 2, v_suppressElabErrors_1126_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 3, v_checkDeprecated_1127_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 4, v_isRecordingDeps_1128_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(v_msg_1116_, v___y_1117_, v___y_1118_, v___x_1130_, v___y_1120_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
lean_dec_ref_known(v___x_1130_, 3);
struct lean_results_1 _res = {v___y_1131_, v___y_1132_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1133_, lean_object* v_msg_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_res_1140_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_ref_1133_, v_msg_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v_res_1140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1140_, 0, _res.v0);
}
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v_ref_1133_);
return v_res_1140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_1141_, lean_object* v_msg_1142_, lean_object* v_declHint_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v___y_1149_; uint8_t v___y_1150_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5(v_msg_1142_, v_declHint_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_ref_1141_, v___y_1149_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1153_, lean_object* v_msg_1154_, lean_object* v_declHint_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
lean_object* v_res_1161_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1153_, v_msg_1154_, v_declHint_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
v_res_1161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1161_, 0, _res.v0);
}
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v_ref_1153_);
return v_res_1161_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__0));
v___x_1164_ = l_Lean_stringToMessageData(v___x_1163_);
return v___x_1164_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__2));
v___x_1167_ = l_Lean_stringToMessageData(v___x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_1168_, lean_object* v_constName_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v___x_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1175_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__1);
v___x_1176_ = 0;
lean_inc(v_constName_1169_);
v___x_1177_ = l_Lean_MessageData_ofConstName(v_constName_1169_, v___x_1176_);
v___x_1178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1175_);
lean_ctor_set(v___x_1178_, 1, v___x_1177_);
v___x_1179_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___closed__3);
v___x_1180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1178_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1168_, v___x_1180_, v_constName_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_1183_, lean_object* v_constName_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1183_, v_constName_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v_ref_1183_);
return v_res_1190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_ref_1197_; 
v_ref_1197_ = lean_ctor_get(v___y_1194_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1197_, v_constName_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v_res_1206_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg(v_constName_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
return v_res_1206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0(lean_object* v_constName_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; lean_object* v_env_1214_; uint8_t v___x_1215_; lean_object* v___x_1216_; 
v___x_1213_ = lean_st_ref_get(v___y_1211_);
v_env_1214_ = lean_ctor_get(v___x_1213_, 0);
lean_inc_ref(v_env_1214_);
lean_dec(v___x_1213_);
v___x_1215_ = 0;
v___x_1216_ = l_Lean_Environment_findConstVal_x3f(v_env_1214_, v_constName_1207_, v___x_1215_);
lean_dec_ref(v_env_1214_);
if (!lean_is_scalar(v___x_1216_))
{
lean_object* v_val_1219_; uint8_t v_tag_1220_; 
lean_dec(v_constName_1207_);
v_val_1219_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_val_1219_);
lean_dec_ref_known(v___x_1216_, 1);
v_tag_1220_ = 0;
struct lean_results_1 _res = {v_val_1219_, v_tag_1220_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg(v_constName_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0___boxed(lean_object* v_constName_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
lean_object* v_res_1227_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0(v_constName_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
v_res_1227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1227_, 0, _res.v0);
}
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__1(lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
if (!lean_is_scalar(v_a_1228_))
{
lean_object* v_head_1231_; lean_object* v_tail_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1241_; 
v_head_1231_ = lean_ctor_get(v_a_1228_, 0);
v_tail_1232_ = lean_ctor_get(v_a_1228_, 1);
v_isSharedCheck_1241_ = !lean_is_exclusive(v_a_1228_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1234_ = v_a_1228_;
v_isShared_1235_ = v_isSharedCheck_1241_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_tail_1232_);
lean_inc(v_head_1231_);
lean_dec(v_a_1228_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1241_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1236_ = l_Lean_mkLevelParam(v_head_1231_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 1, v_a_1229_);
lean_ctor_set(v___x_1234_, 0, v___x_1236_);
v___x_1238_ = v___x_1234_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v___x_1236_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v_a_1229_);
v___x_1238_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
v_a_1228_ = v_tail_1232_;
v_a_1229_ = v___x_1238_;
goto _start;
}
}
}
else
{
lean_object* v___x_1230_; 
v___x_1230_ = l_List_reverse___redArg(v_a_1229_);
return v___x_1230_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0(lean_object* v_constName_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v___y_1248_; uint8_t v___y_1249_; 
lean_inc(v_constName_1242_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0(v_constName_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1248_ = _res.v0;
v___y_1249_ = _res.v1;
}
if (v___y_1249_ == 0)
{
lean_object* v_levelParams_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; uint8_t v_tag_1254_; 
v_levelParams_1250_ = lean_ctor_get(v___y_1248_, 1);
lean_inc(v_levelParams_1250_);
lean_dec(v___y_1248_);
v___x_1251_ = lean_box(0);
v___x_1252_ = l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__1(v_levelParams_1250_, v___x_1251_);
v___x_1253_ = l_Lean_mkConst(v_constName_1242_, v___x_1252_);
v_tag_1254_ = 0;
struct lean_results_1 _res = {v___x_1253_, v_tag_1254_};
return _res;
}
else
{
uint8_t v_tag_1255_; 
lean_dec(v_constName_1242_);
v_tag_1255_ = 1;
struct lean_results_1 _res = {v___y_1248_, v_tag_1255_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0___boxed(lean_object* v_constName_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
lean_object* v_res_1262_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0(v_constName_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
v_res_1262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1262_, 0, _res.v0);
}
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
return v_res_1262_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors(lean_object* v_ref_1263_, lean_object* v_params_1264_, lean_object* v_altVarNames_1265_, lean_object* v_x_1266_, lean_object* v_x_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_){
_start:
{
if (!lean_is_scalar(v_x_1266_))
{
lean_object* v_head_1276_; lean_object* v_tail_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1363_; 
v_head_1276_ = lean_ctor_get(v_x_1266_, 0);
v_tail_1277_ = lean_ctor_get(v_x_1266_, 1);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_x_1266_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1279_ = v_x_1266_;
v_isShared_1280_ = v_isSharedCheck_1363_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_tail_1277_);
lean_inc(v_head_1276_);
lean_dec(v_x_1266_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1363_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___y_1281_; uint8_t v___y_1282_; 
lean_inc(v_head_1276_);
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0(v_head_1276_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___y_1284_; uint8_t v___y_1285_; 
v___x_1283_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v___y_1281_, v___x_1283_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
lean_object* v_paramInfo_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1359_; 
v_paramInfo_1286_ = lean_ctor_get(v___y_1284_, 0);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___y_1284_);
if (v_isSharedCheck_1359_ == 0)
{
lean_object* v_unused_1360_; 
v_unused_1360_ = lean_ctor_get(v___y_1284_, 1);
lean_dec(v_unused_1360_);
v___x_1288_ = v___y_1284_;
v_isShared_1289_ = v_isSharedCheck_1359_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_paramInfo_1286_);
lean_dec(v___y_1284_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1359_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___y_1291_; lean_object* v___y_1292_; uint8_t v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1324_; uint8_t v_fst_1325_; lean_object* v_snd_1326_; lean_object* v_snd_1327_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1354_; 
if (!lean_is_scalar(v_x_1267_))
{
lean_object* v_head_1358_; 
v_head_1358_ = lean_ctor_get(v_x_1267_, 0);
lean_inc(v_head_1358_);
v___y_1354_ = v_head_1358_;
goto v___jp_1353_;
}
else
{
lean_object* v___x_1357_; 
v___x_1357_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
v___y_1354_ = v___x_1357_;
goto v___jp_1353_;
}
v___jp_1290_:
{
lean_object* v___x_1295_; lean_object* v_fst_1296_; lean_object* v_snd_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1322_; 
v___x_1295_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v___y_1294_, v_paramInfo_1286_, v___y_1293_, v_params_1264_, v___y_1292_);
lean_dec_ref(v_paramInfo_1286_);
v_fst_1296_ = lean_ctor_get(v___x_1295_, 0);
v_snd_1297_ = lean_ctor_get(v___x_1295_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1295_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1299_ = v___x_1295_;
v_isShared_1300_ = v_isSharedCheck_1322_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_snd_1297_);
lean_inc(v_fst_1296_);
lean_dec(v___x_1295_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1322_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
uint8_t v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___y_1304_; uint8_t v___y_1305_; 
v___x_1301_ = 1;
v___x_1302_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1302_, 0, v_fst_1296_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*1, v___x_1301_);
v___x_1303_ = lean_array_push(v_altVarNames_1265_, v___x_1302_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors(v_ref_1263_, v_params_1264_, v___x_1303_, v_tail_1277_, v___y_1291_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
v___y_1304_ = _res.v0;
v___y_1305_ = _res.v1;
}
if (v___y_1305_ == 0)
{
lean_object* v_fst_1306_; lean_object* v_snd_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1321_; 
v_fst_1306_ = lean_ctor_get(v___y_1304_, 0);
v_snd_1307_ = lean_ctor_get(v___y_1304_, 1);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___y_1304_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1309_ = v___y_1304_;
v_isShared_1310_ = v_isSharedCheck_1321_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_snd_1307_);
lean_inc(v_fst_1306_);
lean_dec(v___y_1304_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1321_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1312_; 
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 1, v_snd_1297_);
lean_ctor_set(v___x_1309_, 0, v_head_1276_);
v___x_1312_ = v___x_1309_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_head_1276_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_snd_1297_);
v___x_1312_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
lean_object* v___x_1314_; 
if (v_isShared_1280_ == 0)
{
lean_ctor_set(v___x_1279_, 1, v_snd_1307_);
lean_ctor_set(v___x_1279_, 0, v___x_1312_);
v___x_1314_ = v___x_1279_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_snd_1307_);
v___x_1314_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1316_; 
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 1, v___x_1314_);
lean_ctor_set(v___x_1299_, 0, v_fst_1306_);
v___x_1316_ = v___x_1299_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_fst_1306_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v___x_1314_);
v___x_1316_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
uint8_t v_tag_1317_; 
v_tag_1317_ = 0;
struct lean_results_1 _res = {v___x_1316_, v_tag_1317_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_1299_);
lean_dec(v_snd_1297_);
lean_del_object(v___x_1279_);
lean_dec(v_head_1276_);
struct lean_results_1 _res = {v___y_1304_, v___y_1305_};
return _res;
}
}
}
v___jp_1323_:
{
lean_object* v_ref_1328_; 
v_ref_1328_ = lean_ctor_get(v___y_1324_, 0);
lean_inc(v_ref_1328_);
lean_dec_ref(v___y_1324_);
v___y_1291_ = v_snd_1327_;
v___y_1292_ = v_snd_1326_;
v___y_1293_ = v_fst_1325_;
v___y_1294_ = v_ref_1328_;
goto v___jp_1290_;
}
v___jp_1329_:
{
lean_object* v___x_1332_; lean_object* v_fst_1333_; lean_object* v_snd_1334_; uint8_t v___x_1335_; 
lean_inc_ref(v___y_1331_);
v___x_1332_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(v___y_1331_);
v_fst_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_fst_1333_);
v_snd_1334_ = lean_ctor_get(v___x_1332_, 1);
lean_inc(v_snd_1334_);
lean_dec_ref(v___x_1332_);
v___x_1335_ = lean_unbox(v_fst_1333_);
lean_dec(v_fst_1333_);
v___y_1324_ = v___y_1331_;
v_fst_1325_ = v___x_1335_;
v_snd_1326_ = v_snd_1334_;
v_snd_1327_ = v___y_1330_;
goto v___jp_1323_;
}
v___jp_1336_:
{
if (lean_obj_tag(v_tail_1277_) == 0)
{
if (lean_obj_tag(v___y_1339_) == 1)
{
lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1350_; 
v_isSharedCheck_1350_ = !lean_is_exclusive(v___y_1339_);
if (v_isSharedCheck_1350_ == 0)
{
lean_object* v_unused_1351_; lean_object* v_unused_1352_; 
v_unused_1351_ = lean_ctor_get(v___y_1339_, 1);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v___y_1339_, 0);
lean_dec(v_unused_1352_);
v___x_1341_ = v___y_1339_;
v_isShared_1342_ = v_isSharedCheck_1350_;
goto v_resetjp_1340_;
}
else
{
lean_dec(v___y_1339_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1350_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
uint8_t v___x_1343_; lean_object* v___x_1345_; 
v___x_1343_ = 0;
lean_inc(v_ref_1263_);
if (v_isShared_1289_ == 0)
{
lean_ctor_set_tag(v___x_1288_, 6);
lean_ctor_set(v___x_1288_, 1, v_x_1267_);
lean_ctor_set(v___x_1288_, 0, v_ref_1263_);
v___x_1345_ = v___x_1288_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_ref_1263_);
lean_ctor_set(v_reuseFailAlloc_1349_, 1, v_x_1267_);
v___x_1345_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
lean_object* v___x_1347_; 
lean_inc(v___y_1337_);
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 1, v___y_1337_);
lean_ctor_set(v___x_1341_, 0, v___x_1345_);
v___x_1347_ = v___x_1341_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___x_1345_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v___y_1337_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
v___y_1324_ = v___y_1338_;
v_fst_1325_ = v___x_1343_;
v_snd_1326_ = v___x_1347_;
v_snd_1327_ = v___y_1337_;
goto v___jp_1323_;
}
}
}
}
else
{
lean_dec(v___y_1337_);
lean_del_object(v___x_1288_);
lean_dec(v_x_1267_);
v___y_1330_ = v___y_1339_;
v___y_1331_ = v___y_1338_;
goto v___jp_1329_;
}
}
else
{
lean_dec(v___y_1337_);
lean_del_object(v___x_1288_);
lean_dec(v_x_1267_);
v___y_1330_ = v___y_1339_;
v___y_1331_ = v___y_1338_;
goto v___jp_1329_;
}
}
v___jp_1353_:
{
lean_object* v___x_1355_; 
v___x_1355_ = lean_box(0);
if (!lean_is_scalar(v_x_1267_))
{
lean_object* v_tail_1356_; 
v_tail_1356_ = lean_ctor_get(v_x_1267_, 1);
lean_inc(v_tail_1356_);
v___y_1337_ = v___x_1355_;
v___y_1338_ = v___y_1354_;
v___y_1339_ = v_tail_1356_;
goto v___jp_1336_;
}
else
{
v___y_1337_ = v___x_1355_;
v___y_1338_ = v___y_1354_;
v___y_1339_ = v___x_1355_;
goto v___jp_1336_;
}
}
}
}
else
{
uint8_t v_tag_1361_; 
lean_del_object(v___x_1279_);
lean_dec(v_tail_1277_);
lean_dec(v_head_1276_);
lean_dec(v_x_1267_);
lean_dec_ref(v_altVarNames_1265_);
lean_dec(v_ref_1263_);
v_tag_1361_ = 1;
struct lean_results_1 _res = {v___y_1284_, v_tag_1361_};
return _res;
}
}
else
{
uint8_t v_tag_1362_; 
lean_del_object(v___x_1279_);
lean_dec(v_tail_1277_);
lean_dec(v_head_1276_);
lean_dec(v_x_1267_);
lean_dec_ref(v_altVarNames_1265_);
lean_dec(v_ref_1263_);
v_tag_1362_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1362_};
return _res;
}
}
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v_tag_1275_; 
lean_dec(v_x_1267_);
lean_dec(v_ref_1263_);
v___x_1273_ = lean_box(0);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v_altVarNames_1265_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v_tag_1275_ = 0;
struct lean_results_1 _res = {v___x_1274_, v_tag_1275_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors___boxed(lean_object* v_ref_1364_, lean_object* v_params_1365_, lean_object* v_altVarNames_1366_, lean_object* v_x_1367_, lean_object* v_x_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors(v_ref_1364_, v_params_1365_, v_altVarNames_1366_, v_x_1367_, v_x_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v_a_1372_);
lean_dec_ref(v_a_1371_);
lean_dec(v_a_1370_);
lean_dec_ref(v_a_1369_);
lean_dec(v_params_1365_);
return v_res_1374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1375_, lean_object* v_constName_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___redArg(v_constName_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1384_, lean_object* v_constName_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1(v_00_u03b1_1384_, v_constName_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
return v_res_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1392_, lean_object* v_ref_1393_, lean_object* v_constName_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1393_, v_constName_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1402_, lean_object* v_ref_1403_, lean_object* v_constName_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1402_, v_ref_1403_, v_constName_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v___y_1408_);
lean_dec_ref(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v_ref_1403_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1411_, lean_object* v_ref_1412_, lean_object* v_msg_1413_, lean_object* v_declHint_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1412_, v_msg_1413_, v_declHint_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1422_, lean_object* v_ref_1423_, lean_object* v_msg_1424_, lean_object* v_declHint_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4(v_00_u03b1_1422_, v_ref_1423_, v_msg_1424_, v_declHint_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec(v_ref_1423_);
return v_res_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object* v_msg_1432_, lean_object* v_declHint_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_1432_, v_declHint_1433_, v___y_1437_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1441_, lean_object* v_declHint_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__5_spec__6(v_msg_1441_, v_declHint_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
return v_res_1448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_1449_, lean_object* v_ref_1450_, lean_object* v_msg_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_ref_1450_, v_msg_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1459_, lean_object* v_ref_1460_, lean_object* v_msg_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v_res_1467_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(v_00_u03b1_1459_, v_ref_1460_, v_msg_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v_ref_1460_);
return v_res_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_1468_, lean_object* v_msg_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(v_msg_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1477_, lean_object* v_msg_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8(v_00_u03b1_1477_, v_msg_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
return v_res_1484_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1(lean_object* v_e_1485_, lean_object* v_cont_1486_, lean_object* v_g_1487_, lean_object* v_fs_1488_, lean_object* v_clears_1489_, lean_object* v_a_1490_, lean_object* v_ref_1491_, lean_object* v_a_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
uint8_t v___x_1500_; 
v___x_1500_ = l_Lean_Expr_isFVar(v_e_1485_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_dec(v_ref_1491_);
lean_dec_ref(v_e_1485_);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc_ref(v___y_1495_);
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
v___x_1501_ = lean_apply_11(v_cont_1486_, v_g_1487_, v_fs_1488_, v_clears_1489_, v_a_1490_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1501_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1501_);
lean_dec_ref(v___x_1501_);
return _res;
}
else
{
lean_object* v___y_1502_; uint8_t v___y_1503_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_ref_1491_, v_e_1485_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
lean_object* v___x_1504_; 
lean_dec(v___y_1502_);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc_ref(v___y_1495_);
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
v___x_1504_ = lean_apply_11(v_cont_1486_, v_g_1487_, v_fs_1488_, v_clears_1489_, v_a_1490_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1504_);
lean_dec_ref(v___x_1504_);
return _res;
}
else
{
uint8_t v_tag_1505_; 
lean_dec(v_a_1490_);
lean_dec_ref(v_clears_1489_);
lean_dec(v_fs_1488_);
lean_dec(v_g_1487_);
lean_dec_ref(v_cont_1486_);
v_tag_1505_ = 1;
struct lean_results_1 _res = {v___y_1502_, v_tag_1505_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1___boxed(lean_object* v_e_1506_, lean_object* v_cont_1507_, lean_object* v_g_1508_, lean_object* v_fs_1509_, lean_object* v_clears_1510_, lean_object* v_a_1511_, lean_object* v_ref_1512_, lean_object* v_a_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
lean_object* v_res_1521_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1(v_e_1506_, v_cont_1507_, v_g_1508_, v_fs_1509_, v_clears_1510_, v_a_1511_, v_ref_1512_, v_a_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
v_res_1521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1521_, 0, _res.v0);
}
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v_a_1513_);
return v_res_1521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0(lean_object* v_x_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
lean_object* v___x_1530_; 
lean_inc(v___y_1524_);
lean_inc_ref(v___y_1523_);
v___x_1530_ = lean_apply_7(v_x_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1530_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1530_);
lean_dec_ref(v___x_1530_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0___boxed(lean_object* v_x_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
lean_object* v_res_1539_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0(v_x_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v_res_1539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1539_, 0, _res.v0);
}
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
return v_res_1539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(lean_object* v_mvarId_1540_, lean_object* v_x_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v___f_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
lean_inc(v___y_1543_);
lean_inc_ref(v___y_1542_);
v___f_1549_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1549_, 0, v_x_1541_);
lean_closure_set(v___f_1549_, 1, v___y_1542_);
lean_closure_set(v___f_1549_, 2, v___y_1543_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1540_, v___f_1549_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
struct lean_results_1 _res = {v___y_1550_, v___y_1551_};
return _res;
}
else
{
uint8_t v_tag_1552_; 
v_tag_1552_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg___boxed(lean_object* v_mvarId_1553_, lean_object* v_x_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v_res_1562_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v_mvarId_1553_, v_x_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
v_res_1562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1562_, 0, _res.v0);
}
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
return v_res_1562_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__0));
v___x_1565_ = l_Lean_stringToMessageData(v___x_1564_);
return v___x_1565_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__2));
v___x_1568_ = l_Lean_stringToMessageData(v___x_1567_);
return v___x_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0(lean_object* v_x_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
if (lean_ptr_tag(v_x_1569_) == 1)
{
lean_object* v_fvarId_1575_; uint8_t v_tag_1576_; 
v_fvarId_1575_ = lean_ctor_get(v_x_1569_, 0);
lean_inc(v_fvarId_1575_);
lean_dec_ref_known(v_x_1569_, 1);
v_tag_1576_ = 0;
struct lean_results_1 _res = {v_fvarId_1575_, v_tag_1576_};
return _res;
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1577_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1);
v___x_1578_ = l_Lean_MessageData_ofExpr(v_x_1569_);
v___x_1579_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1577_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
v___x_1580_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__3);
v___x_1581_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1579_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8___redArg(v___x_1581_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___boxed(lean_object* v_x_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0(v_x_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12(lean_object* v_x_1596_, lean_object* v_x_1597_){
_start:
{
if (!lean_is_scalar(v_x_1597_))
{
lean_object* v_head_1598_; lean_object* v_tail_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1621_; 
v_head_1598_ = lean_ctor_get(v_x_1597_, 0);
v_tail_1599_ = lean_ctor_get(v_x_1597_, 1);
v_isSharedCheck_1621_ = !lean_is_exclusive(v_x_1597_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1601_ = v_x_1597_;
v_isShared_1602_ = v_isSharedCheck_1621_;
goto v_resetjp_1600_;
}
else
{
lean_inc(v_tail_1599_);
lean_inc(v_head_1598_);
lean_dec(v_x_1597_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1621_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v_before_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1619_; 
v_before_1603_ = lean_ctor_get(v_head_1598_, 0);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_head_1598_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v_head_1598_, 1);
lean_dec(v_unused_1620_);
v___x_1605_ = v_head_1598_;
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_before_1603_);
lean_dec(v_head_1598_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1607_; lean_object* v___x_1609_; 
v___x_1607_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9));
if (v_isShared_1606_ == 0)
{
lean_ctor_set_tag(v___x_1605_, 8);
lean_ctor_set(v___x_1605_, 1, v___x_1607_);
lean_ctor_set(v___x_1605_, 0, v_x_1596_);
v___x_1609_ = v___x_1605_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_x_1596_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___x_1607_);
v___x_1609_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1610_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12___closed__2));
if (v_isShared_1602_ == 0)
{
lean_ctor_set_tag(v___x_1601_, 8);
lean_ctor_set(v___x_1601_, 1, v___x_1610_);
lean_ctor_set(v___x_1601_, 0, v___x_1609_);
v___x_1612_ = v___x_1601_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1609_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1613_ = l_Lean_MessageData_ofSyntax(v_before_1603_);
v___x_1614_ = l_Lean_indentD(v___x_1613_);
v___x_1615_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1612_);
lean_ctor_set(v___x_1615_, 1, v___x_1614_);
v_x_1596_ = v___x_1615_;
v_x_1597_ = v_tail_1599_;
goto _start;
}
}
}
}
}
else
{
return v_x_1596_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11(lean_object* v_opts_1622_, lean_object* v_opt_1623_){
_start:
{
lean_object* v_name_1624_; lean_object* v_defValue_1625_; lean_object* v_map_1626_; lean_object* v___x_1627_; 
v_name_1624_ = lean_ctor_get(v_opt_1623_, 0);
v_defValue_1625_ = lean_ctor_get(v_opt_1623_, 1);
v_map_1626_ = lean_ctor_get(v_opts_1622_, 0);
v___x_1627_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1626_, v_name_1624_);
if (!lean_is_scalar(v___x_1627_))
{
lean_object* v_val_1629_; 
v_val_1629_ = lean_ctor_get(v___x_1627_, 0);
lean_inc(v_val_1629_);
lean_dec_ref_known(v___x_1627_, 1);
if (lean_obj_tag(v_val_1629_) == 1)
{
uint8_t v_v_1630_; 
v_v_1630_ = lean_ctor_get_uint8(v_val_1629_, 0);
lean_dec_ref_known(v_val_1629_, 0);
return v_v_1630_;
}
else
{
uint8_t v___x_1631_; 
lean_dec(v_val_1629_);
v___x_1631_ = lean_unbox(v_defValue_1625_);
return v___x_1631_;
}
}
else
{
uint8_t v___x_1628_; 
v___x_1628_ = lean_unbox(v_defValue_1625_);
return v___x_1628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11___boxed(lean_object* v_opts_1632_, lean_object* v_opt_1633_){
_start:
{
uint8_t v_res_1634_; lean_object* v_r_1635_; 
v_res_1634_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11(v_opts_1632_, v_opt_1633_);
lean_dec_ref(v_opt_1633_);
lean_dec_ref(v_opts_1632_);
v_r_1635_ = lean_box(v_res_1634_);
return v_r_1635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg(lean_object* v_msgData_1641_, lean_object* v_macroStack_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; uint8_t v___x_1647_; 
v___x_1645_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1643_);
v___x_1646_ = l_Lean_Elab_pp_macroStack;
v___x_1647_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__11(v___x_1645_, v___x_1646_);
lean_dec_ref(v___x_1645_);
if (v___x_1647_ == 0)
{
uint8_t v_tag_1648_; 
lean_dec(v_macroStack_1642_);
v_tag_1648_ = 0;
struct lean_results_1 _res = {v_msgData_1641_, v_tag_1648_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1642_))
{
lean_object* v_head_1650_; lean_object* v_after_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1666_; 
v_head_1650_ = lean_ctor_get(v_macroStack_1642_, 0);
lean_inc(v_head_1650_);
v_after_1651_ = lean_ctor_get(v_head_1650_, 1);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_head_1650_);
if (v_isSharedCheck_1666_ == 0)
{
lean_object* v_unused_1667_; 
v_unused_1667_ = lean_ctor_get(v_head_1650_, 0);
lean_dec(v_unused_1667_);
v___x_1653_ = v_head_1650_;
v_isShared_1654_ = v_isSharedCheck_1666_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_after_1651_);
lean_dec(v_head_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1666_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1655_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instToMessageData_fmt___closed__9));
if (v_isShared_1654_ == 0)
{
lean_ctor_set_tag(v___x_1653_, 8);
lean_ctor_set(v___x_1653_, 1, v___x_1655_);
lean_ctor_set(v___x_1653_, 0, v_msgData_1641_);
v___x_1657_ = v___x_1653_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_msgData_1641_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v_msgData_1662_; lean_object* v___x_1663_; uint8_t v_tag_1664_; 
v___x_1658_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___closed__2));
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1657_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
v___x_1660_ = l_Lean_MessageData_ofSyntax(v_after_1651_);
v___x_1661_ = l_Lean_indentD(v___x_1660_);
v_msgData_1662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1662_, 0, v___x_1659_);
lean_ctor_set(v_msgData_1662_, 1, v___x_1661_);
v___x_1663_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9_spec__12(v_msgData_1662_, v_macroStack_1642_);
v_tag_1664_ = 0;
struct lean_results_1 _res = {v___x_1663_, v_tag_1664_};
return _res;
}
}
}
else
{
uint8_t v_tag_1649_; 
v_tag_1649_ = 0;
struct lean_results_1 _res = {v_msgData_1641_, v_tag_1649_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg___boxed(lean_object* v_msgData_1668_, lean_object* v_macroStack_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_){
_start:
{
lean_object* v_res_1672_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg(v_msgData_1668_, v_macroStack_1669_, v___y_1670_);
v_res_1672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1672_, 0, _res.v0);
}
lean_dec_ref(v___y_1670_);
return v_res_1672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg(lean_object* v_msg_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v_ref_1681_; lean_object* v_macroStack_1682_; lean_object* v___x_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; lean_object* v___y_1686_; uint8_t v___y_1687_; lean_object* v___x_1688_; uint8_t v_tag_1689_; 
v_ref_1681_ = lean_ctor_get(v___y_1678_, 2);
v_macroStack_1682_ = lean_ctor_get(v___y_1674_, 1);
v___x_1683_ = l_Lean_Elab_getBetterRef(v_ref_1681_, v_macroStack_1682_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(v_msg_1673_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
lean_inc(v_macroStack_1682_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg(v___y_1684_, v_macroStack_1682_, v___y_1678_);
v___y_1686_ = _res.v0;
v___y_1687_ = _res.v1;
}
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1683_);
lean_ctor_set(v___x_1688_, 1, v___y_1686_);
v_tag_1689_ = 1;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg___boxed(lean_object* v_msg_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg(v_msg_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
return v_res_1698_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__0));
v___x_1701_ = l_Lean_stringToMessageData(v___x_1700_);
return v___x_1701_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__2));
v___x_1704_ = l_Lean_stringToMessageData(v___x_1703_);
return v___x_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(lean_object* v_e_1705_, lean_object* v_a_1706_, lean_object* v_00_u03b1_1707_, lean_object* v_x_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1716_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__0___closed__1);
v___x_1717_ = l_Lean_MessageData_ofExpr(v_e_1705_);
v___x_1718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1716_);
lean_ctor_set(v___x_1718_, 1, v___x_1717_);
v___x_1719_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__1);
v___x_1720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1718_);
lean_ctor_set(v___x_1720_, 1, v___x_1719_);
v___x_1721_ = l_Lean_MessageData_ofExpr(v_a_1706_);
v___x_1722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1720_);
lean_ctor_set(v___x_1722_, 1, v___x_1721_);
v___x_1723_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___closed__3);
v___x_1724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1722_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg(v___x_1724_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5___boxed(lean_object* v_e_1727_, lean_object* v_a_1728_, lean_object* v_00_u03b1_1729_, lean_object* v_x_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(v_e_1727_, v_a_1728_, v_00_u03b1_1729_, v_x_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
return v_res_1738_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0(lean_object* v_x_1739_, lean_object* v_x_1740_){
_start:
{
if (!lean_is_scalar(v_x_1739_))
{
if (!lean_is_scalar(v_x_1740_))
{
lean_object* v_val_1744_; lean_object* v_val_1745_; uint8_t v___x_1746_; 
v_val_1744_ = lean_ctor_get(v_x_1739_, 0);
v_val_1745_ = lean_ctor_get(v_x_1740_, 0);
v___x_1746_ = lean_name_eq(v_val_1744_, v_val_1745_);
return v___x_1746_;
}
else
{
uint8_t v___x_1743_; 
v___x_1743_ = 0;
return v___x_1743_;
}
}
else
{
if (!lean_is_scalar(v_x_1740_))
{
uint8_t v___x_1742_; 
v___x_1742_ = 0;
return v___x_1742_;
}
else
{
uint8_t v___x_1741_; 
v___x_1741_ = 1;
return v___x_1741_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0___boxed(lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
uint8_t v_res_1749_; lean_object* v_r_1750_; 
v_res_1749_ = l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0(v_x_1747_, v_x_1748_);
lean_dec(v_x_1748_);
lean_dec(v_x_1747_);
v_r_1750_ = lean_box(v_res_1749_);
return v_r_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___lam__0(lean_object* v_fst_1751_, lean_object* v_snd_1752_){
_start:
{
lean_object* v___x_1753_; 
v___x_1753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1753_, 0, v_fst_1751_);
lean_ctor_set(v___x_1753_, 1, v_snd_1752_);
return v___x_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13___redArg(lean_object* v_x_1754_, lean_object* v_x_1755_, lean_object* v_x_1756_, lean_object* v_x_1757_){
_start:
{
lean_object* v_ks_1758_; lean_object* v_vs_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1783_; 
v_ks_1758_ = lean_ctor_get(v_x_1754_, 0);
v_vs_1759_ = lean_ctor_get(v_x_1754_, 1);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_x_1754_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1761_ = v_x_1754_;
v_isShared_1762_ = v_isSharedCheck_1783_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_vs_1759_);
lean_inc(v_ks_1758_);
lean_dec(v_x_1754_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1783_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = lean_array_get_size(v_ks_1758_);
v___x_1764_ = lean_nat_dec_lt(v_x_1755_, v___x_1763_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1768_; 
lean_dec(v_x_1755_);
v___x_1765_ = lean_array_push(v_ks_1758_, v_x_1756_);
v___x_1766_ = lean_array_push(v_vs_1759_, v_x_1757_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v___x_1766_);
lean_ctor_set(v___x_1761_, 0, v___x_1765_);
v___x_1768_ = v___x_1761_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1765_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v___x_1766_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
else
{
lean_object* v_k_x27_1770_; uint8_t v___x_1771_; 
v_k_x27_1770_ = lean_array_fget_borrowed(v_ks_1758_, v_x_1755_);
v___x_1771_ = l_Lean_instBEqMVarId_beq(v_x_1756_, v_k_x27_1770_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1773_; 
if (v_isShared_1762_ == 0)
{
v___x_1773_ = v___x_1761_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_ks_1758_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_vs_1759_);
v___x_1773_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = lean_unsigned_to_nat(1u);
v___x_1775_ = lean_nat_add(v_x_1755_, v___x_1774_);
lean_dec(v_x_1755_);
v_x_1754_ = v___x_1773_;
v_x_1755_ = v___x_1775_;
goto _start;
}
}
else
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1778_ = lean_array_fset(v_ks_1758_, v_x_1755_, v_x_1756_);
v___x_1779_ = lean_array_fset(v_vs_1759_, v_x_1755_, v_x_1757_);
lean_dec(v_x_1755_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v___x_1779_);
lean_ctor_set(v___x_1761_, 0, v___x_1778_);
v___x_1781_ = v___x_1761_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1778_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10___redArg(lean_object* v_n_1784_, lean_object* v_k_1785_, lean_object* v_v_1786_){
_start:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = lean_unsigned_to_nat(0u);
v___x_1788_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13___redArg(v_n_1784_, v___x_1787_, v_k_1785_, v_v_1786_);
return v___x_1788_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(lean_object* v_x_1790_, size_t v_x_1791_, size_t v_x_1792_, lean_object* v_x_1793_, lean_object* v_x_1794_){
_start:
{
if (lean_ptr_tag(v_x_1790_) == 0)
{
lean_object* v_es_1795_; size_t v___x_1796_; size_t v___x_1797_; lean_object* v_j_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_es_1795_ = lean_ctor_get(v_x_1790_, 0);
v___x_1796_ = ((size_t)31ULL);
v___x_1797_ = lean_usize_land(v_x_1791_, v___x_1796_);
v_j_1798_ = lean_usize_to_nat(v___x_1797_);
v___x_1799_ = lean_array_get_size(v_es_1795_);
v___x_1800_ = lean_nat_dec_lt(v_j_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_dec(v_j_1798_);
lean_dec(v_x_1794_);
lean_dec(v_x_1793_);
return v_x_1790_;
}
else
{
lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1840_; 
lean_inc_ref(v_es_1795_);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_x_1790_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; 
v_unused_1841_ = lean_ctor_get(v_x_1790_, 0);
lean_dec(v_unused_1841_);
v___x_1802_ = v_x_1790_;
v_isShared_1803_ = v_isSharedCheck_1840_;
goto v_resetjp_1801_;
}
else
{
lean_dec(v_x_1790_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1840_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v_xs_1804_; lean_object* v_v_1805_; lean_object* v___x_1806_; lean_object* v_xs_x27_1807_; lean_object* v___y_1809_; 
v_xs_1804_ = lean_ensure_exclusive_array(v_es_1795_);
v_v_1805_ = lean_array_fget_borrowed(v_xs_1804_, v_j_1798_);
v___x_1806_ = lean_box(0);
v_xs_x27_1807_ = lean_array_fset_exclusive_no_dec(v_xs_1804_, v_j_1798_, v___x_1806_);
switch(lean_obj_tag(v_v_1805_))
{
case 0:
{
lean_object* v_key_1814_; lean_object* v_val_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1825_; 
v_key_1814_ = lean_ctor_get(v_v_1805_, 0);
v_val_1815_ = lean_ctor_get(v_v_1805_, 1);
v_isSharedCheck_1825_ = !lean_is_exclusive(v_v_1805_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1817_ = v_v_1805_;
v_isShared_1818_ = v_isSharedCheck_1825_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_val_1815_);
lean_inc(v_key_1814_);
lean_dec(v_v_1805_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1825_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
uint8_t v___x_1819_; 
v___x_1819_ = l_Lean_instBEqMVarId_beq(v_x_1793_, v_key_1814_);
if (v___x_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
lean_del_object(v___x_1817_);
v___x_1820_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1814_, v_val_1815_, v_x_1793_, v_x_1794_);
v___x_1821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1820_);
v___y_1809_ = v___x_1821_;
goto v___jp_1808_;
}
else
{
lean_object* v___x_1823_; 
lean_dec(v_val_1815_);
lean_dec(v_key_1814_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 1, v_x_1794_);
lean_ctor_set(v___x_1817_, 0, v_x_1793_);
v___x_1823_ = v___x_1817_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_x_1793_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_x_1794_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
v___y_1809_ = v___x_1823_;
goto v___jp_1808_;
}
}
}
}
case 1:
{
lean_object* v_node_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1838_; 
v_node_1826_ = lean_ctor_get(v_v_1805_, 0);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_v_1805_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1828_ = v_v_1805_;
v_isShared_1829_ = v_isSharedCheck_1838_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_node_1826_);
lean_dec(v_v_1805_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1838_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
size_t v___x_1830_; size_t v___x_1831_; size_t v___x_1832_; size_t v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1836_; 
v___x_1830_ = ((size_t)5ULL);
v___x_1831_ = lean_usize_shift_right(v_x_1791_, v___x_1830_);
v___x_1832_ = ((size_t)1ULL);
v___x_1833_ = lean_usize_add(v_x_1792_, v___x_1832_);
v___x_1834_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(v_node_1826_, v___x_1831_, v___x_1833_, v_x_1793_, v_x_1794_);
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 0, v___x_1834_);
v___x_1836_ = v___x_1828_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v___x_1834_);
v___x_1836_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
v___y_1809_ = v___x_1836_;
goto v___jp_1808_;
}
}
}
case 2:
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1839_, 0, v_x_1793_);
lean_ctor_set(v___x_1839_, 1, v_x_1794_);
v___y_1809_ = v___x_1839_;
goto v___jp_1808_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1808_:
{
lean_object* v___x_1810_; lean_object* v___x_1812_; 
v___x_1810_ = lean_array_fset(v_xs_x27_1807_, v_j_1798_, v___y_1809_);
lean_dec(v_j_1798_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v___x_1810_);
v___x_1812_ = v___x_1802_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1810_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
}
}
}
else
{
lean_object* v_ks_1842_; lean_object* v_vs_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1861_; 
v_ks_1842_ = lean_ctor_get(v_x_1790_, 0);
v_vs_1843_ = lean_ctor_get(v_x_1790_, 1);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_x_1790_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1845_ = v_x_1790_;
v_isShared_1846_ = v_isSharedCheck_1861_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_vs_1843_);
lean_inc(v_ks_1842_);
lean_dec(v_x_1790_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1861_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1848_; 
if (v_isShared_1846_ == 0)
{
v___x_1848_ = v___x_1845_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_ks_1842_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v_vs_1843_);
v___x_1848_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
lean_object* v_newNode_1849_; size_t v___x_1850_; uint8_t v___x_1851_; 
v_newNode_1849_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10___redArg(v___x_1848_, v_x_1793_, v_x_1794_);
v___x_1850_ = ((size_t)7ULL);
v___x_1851_ = lean_usize_dec_le(v___x_1850_, v_x_1792_);
if (v___x_1851_ == 0)
{
lean_object* v___x_1852_; lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1852_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1849_);
v___x_1853_ = lean_unsigned_to_nat(4u);
v___x_1854_ = lean_nat_dec_lt(v___x_1852_, v___x_1853_);
lean_dec(v___x_1852_);
if (v___x_1854_ == 0)
{
lean_object* v_ks_1855_; lean_object* v_vs_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
v_ks_1855_ = lean_ctor_get(v_newNode_1849_, 0);
lean_inc_ref(v_ks_1855_);
v_vs_1856_ = lean_ctor_get(v_newNode_1849_, 1);
lean_inc_ref(v_vs_1856_);
lean_dec_ref(v_newNode_1849_);
v___x_1857_ = lean_unsigned_to_nat(0u);
v___x_1858_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___closed__0);
v___x_1859_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg(v_x_1792_, v_ks_1855_, v_vs_1856_, v___x_1857_, v___x_1858_);
lean_dec_ref(v_vs_1856_);
lean_dec_ref(v_ks_1855_);
return v___x_1859_;
}
else
{
return v_newNode_1849_;
}
}
else
{
return v_newNode_1849_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg(size_t v_depth_1862_, lean_object* v_keys_1863_, lean_object* v_vals_1864_, lean_object* v_i_1865_, lean_object* v_entries_1866_){
_start:
{
lean_object* v___x_1867_; uint8_t v___x_1868_; 
v___x_1867_ = lean_array_get_size(v_keys_1863_);
v___x_1868_ = lean_nat_dec_lt(v_i_1865_, v___x_1867_);
if (v___x_1868_ == 0)
{
lean_dec(v_i_1865_);
return v_entries_1866_;
}
else
{
lean_object* v_k_1869_; lean_object* v_v_1870_; uint64_t v___x_1871_; size_t v_h_1872_; size_t v___x_1873_; lean_object* v___x_1874_; size_t v___x_1875_; size_t v___x_1876_; size_t v___x_1877_; size_t v_h_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; 
v_k_1869_ = lean_array_fget_borrowed(v_keys_1863_, v_i_1865_);
v_v_1870_ = lean_array_fget_borrowed(v_vals_1864_, v_i_1865_);
v___x_1871_ = l_Lean_instHashableMVarId_hash(v_k_1869_);
v_h_1872_ = lean_uint64_to_usize(v___x_1871_);
v___x_1873_ = ((size_t)5ULL);
v___x_1874_ = lean_unsigned_to_nat(1u);
v___x_1875_ = ((size_t)1ULL);
v___x_1876_ = lean_usize_sub(v_depth_1862_, v___x_1875_);
v___x_1877_ = lean_usize_mul(v___x_1873_, v___x_1876_);
v_h_1878_ = lean_usize_shift_right(v_h_1872_, v___x_1877_);
v___x_1879_ = lean_nat_add(v_i_1865_, v___x_1874_);
lean_dec(v_i_1865_);
lean_inc(v_v_1870_);
lean_inc(v_k_1869_);
v___x_1880_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(v_entries_1866_, v_h_1878_, v_depth_1862_, v_k_1869_, v_v_1870_);
v_i_1865_ = v___x_1879_;
v_entries_1866_ = v___x_1880_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg___boxed(lean_object* v_depth_1882_, lean_object* v_keys_1883_, lean_object* v_vals_1884_, lean_object* v_i_1885_, lean_object* v_entries_1886_){
_start:
{
size_t v_depth_boxed_1887_; lean_object* v_res_1888_; 
v_depth_boxed_1887_ = lean_unbox_usize(v_depth_1882_);
lean_dec(v_depth_1882_);
v_res_1888_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg(v_depth_boxed_1887_, v_keys_1883_, v_vals_1884_, v_i_1885_, v_entries_1886_);
lean_dec_ref(v_vals_1884_);
lean_dec_ref(v_keys_1883_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg___boxed(lean_object* v_x_1889_, lean_object* v_x_1890_, lean_object* v_x_1891_, lean_object* v_x_1892_, lean_object* v_x_1893_){
_start:
{
size_t v_x_16872__boxed_1894_; size_t v_x_16873__boxed_1895_; lean_object* v_res_1896_; 
v_x_16872__boxed_1894_ = lean_unbox_usize(v_x_1890_);
lean_dec(v_x_1890_);
v_x_16873__boxed_1895_ = lean_unbox_usize(v_x_1891_);
lean_dec(v_x_1891_);
v_res_1896_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(v_x_1889_, v_x_16872__boxed_1894_, v_x_16873__boxed_1895_, v_x_1892_, v_x_1893_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5___redArg(lean_object* v_x_1897_, lean_object* v_x_1898_, lean_object* v_x_1899_){
_start:
{
uint64_t v___x_1900_; size_t v___x_1901_; size_t v___x_1902_; lean_object* v___x_1903_; 
v___x_1900_ = l_Lean_instHashableMVarId_hash(v_x_1898_);
v___x_1901_ = lean_uint64_to_usize(v___x_1900_);
v___x_1902_ = ((size_t)1ULL);
v___x_1903_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(v_x_1897_, v___x_1901_, v___x_1902_, v_x_1898_, v_x_1899_);
return v___x_1903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg(lean_object* v_mvarId_1904_, lean_object* v_val_1905_, lean_object* v___y_1906_){
_start:
{
lean_object* v___x_1908_; lean_object* v_mctx_1909_; lean_object* v_cache_1910_; lean_object* v_zetaDeltaFVarIds_1911_; lean_object* v_postponed_1912_; lean_object* v_diag_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1942_; 
v___x_1908_ = lean_st_ref_take(v___y_1906_);
v_mctx_1909_ = lean_ctor_get(v___x_1908_, 0);
v_cache_1910_ = lean_ctor_get(v___x_1908_, 1);
v_zetaDeltaFVarIds_1911_ = lean_ctor_get(v___x_1908_, 2);
v_postponed_1912_ = lean_ctor_get(v___x_1908_, 3);
v_diag_1913_ = lean_ctor_get(v___x_1908_, 4);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1915_ = v___x_1908_;
v_isShared_1916_ = v_isSharedCheck_1942_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_diag_1913_);
lean_inc(v_postponed_1912_);
lean_inc(v_zetaDeltaFVarIds_1911_);
lean_inc(v_cache_1910_);
lean_inc(v_mctx_1909_);
lean_dec(v___x_1908_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1942_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v_depth_1917_; lean_object* v_levelAssignDepth_1918_; lean_object* v_lmvarCounter_1919_; lean_object* v_mvarCounter_1920_; lean_object* v_lDecls_1921_; lean_object* v_decls_1922_; lean_object* v_userNames_1923_; lean_object* v_lAssignment_1924_; lean_object* v_eAssignment_1925_; lean_object* v_dAssignment_1926_; lean_object* v_instanceTypedMVars_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1941_; 
v_depth_1917_ = lean_ctor_get(v_mctx_1909_, 0);
v_levelAssignDepth_1918_ = lean_ctor_get(v_mctx_1909_, 1);
v_lmvarCounter_1919_ = lean_ctor_get(v_mctx_1909_, 2);
v_mvarCounter_1920_ = lean_ctor_get(v_mctx_1909_, 3);
v_lDecls_1921_ = lean_ctor_get(v_mctx_1909_, 4);
v_decls_1922_ = lean_ctor_get(v_mctx_1909_, 5);
v_userNames_1923_ = lean_ctor_get(v_mctx_1909_, 6);
v_lAssignment_1924_ = lean_ctor_get(v_mctx_1909_, 7);
v_eAssignment_1925_ = lean_ctor_get(v_mctx_1909_, 8);
v_dAssignment_1926_ = lean_ctor_get(v_mctx_1909_, 9);
v_instanceTypedMVars_1927_ = lean_ctor_get(v_mctx_1909_, 10);
v_isSharedCheck_1941_ = !lean_is_exclusive(v_mctx_1909_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1929_ = v_mctx_1909_;
v_isShared_1930_ = v_isSharedCheck_1941_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_instanceTypedMVars_1927_);
lean_inc(v_dAssignment_1926_);
lean_inc(v_eAssignment_1925_);
lean_inc(v_lAssignment_1924_);
lean_inc(v_userNames_1923_);
lean_inc(v_decls_1922_);
lean_inc(v_lDecls_1921_);
lean_inc(v_mvarCounter_1920_);
lean_inc(v_lmvarCounter_1919_);
lean_inc(v_levelAssignDepth_1918_);
lean_inc(v_depth_1917_);
lean_dec(v_mctx_1909_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1941_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1931_ = lean_box(0);
v___x_1932_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5___redArg(v_eAssignment_1925_, v_mvarId_1904_, v_val_1905_);
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 8, v___x_1932_);
v___x_1934_ = v___x_1929_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_depth_1917_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v_levelAssignDepth_1918_);
lean_ctor_set(v_reuseFailAlloc_1940_, 2, v_lmvarCounter_1919_);
lean_ctor_set(v_reuseFailAlloc_1940_, 3, v_mvarCounter_1920_);
lean_ctor_set(v_reuseFailAlloc_1940_, 4, v_lDecls_1921_);
lean_ctor_set(v_reuseFailAlloc_1940_, 5, v_decls_1922_);
lean_ctor_set(v_reuseFailAlloc_1940_, 6, v_userNames_1923_);
lean_ctor_set(v_reuseFailAlloc_1940_, 7, v_lAssignment_1924_);
lean_ctor_set(v_reuseFailAlloc_1940_, 8, v___x_1932_);
lean_ctor_set(v_reuseFailAlloc_1940_, 9, v_dAssignment_1926_);
lean_ctor_set(v_reuseFailAlloc_1940_, 10, v_instanceTypedMVars_1927_);
v___x_1934_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1936_; 
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 0, v___x_1934_);
v___x_1936_ = v___x_1915_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1934_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_cache_1910_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v_zetaDeltaFVarIds_1911_);
lean_ctor_set(v_reuseFailAlloc_1939_, 3, v_postponed_1912_);
lean_ctor_set(v_reuseFailAlloc_1939_, 4, v_diag_1913_);
v___x_1936_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
lean_object* v___x_1937_; uint8_t v_tag_1938_; 
v___x_1937_ = lean_st_ref_put(v___y_1906_, v___x_1936_);
v_tag_1938_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1938_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg___boxed(lean_object* v_mvarId_1943_, lean_object* v_val_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v_res_1947_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg(v_mvarId_1943_, v_val_1944_, v___y_1945_);
v_res_1947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1947_, 0, _res.v0);
}
lean_dec(v___y_1945_);
return v_res_1947_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
return v___x_1948_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4(lean_object* v_msg_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___x_1957_; lean_object* v___x_13632__overap_1958_; lean_object* v___x_1959_; 
v___x_1957_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0, &l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___closed__0);
v___x_13632__overap_1958_ = lean_panic_fn_borrowed(v___x_1957_, v_msg_1949_);
lean_inc(v___y_1955_);
lean_inc_ref(v___y_1954_);
lean_inc(v___y_1953_);
lean_inc_ref(v___y_1952_);
lean_inc(v___y_1951_);
lean_inc_ref(v___y_1950_);
v___x_1959_ = lean_apply_7(v___x_13632__overap_1958_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1959_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1959_);
lean_dec_ref(v___x_1959_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4___boxed(lean_object* v_msg_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4(v_msg_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_);
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec_ref(v___y_1963_);
lean_dec(v___y_1962_);
lean_dec_ref(v___y_1961_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6(lean_object* v_as_1969_, size_t v_i_1970_, size_t v_stop_1971_, lean_object* v_b_1972_){
_start:
{
uint8_t v___x_1973_; 
v___x_1973_ = lean_usize_dec_eq(v_i_1970_, v_stop_1971_);
if (v___x_1973_ == 0)
{
lean_object* v___x_1974_; lean_object* v_fst_1975_; lean_object* v_snd_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; size_t v___x_1979_; size_t v___x_1980_; 
v___x_1974_ = lean_array_uget_borrowed(v_as_1969_, v_i_1970_);
v_fst_1975_ = lean_ctor_get(v___x_1974_, 0);
v_snd_1976_ = lean_ctor_get(v___x_1974_, 1);
lean_inc(v_snd_1976_);
v___x_1977_ = l_Lean_mkFVar(v_snd_1976_);
lean_inc(v_fst_1975_);
v___x_1978_ = l_Lean_Meta_FVarSubst_insert(v_b_1972_, v_fst_1975_, v___x_1977_);
v___x_1979_ = ((size_t)1ULL);
v___x_1980_ = lean_usize_add(v_i_1970_, v___x_1979_);
v_i_1970_ = v___x_1980_;
v_b_1972_ = v___x_1978_;
goto _start;
}
else
{
return v_b_1972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6___boxed(lean_object* v_as_1982_, lean_object* v_i_1983_, lean_object* v_stop_1984_, lean_object* v_b_1985_){
_start:
{
size_t v_i_boxed_1986_; size_t v_stop_boxed_1987_; lean_object* v_res_1988_; 
v_i_boxed_1986_ = lean_unbox_usize(v_i_1983_);
lean_dec(v_i_1983_);
v_stop_boxed_1987_ = lean_unbox_usize(v_stop_1984_);
lean_dec(v_stop_1984_);
v_res_1988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6(v_as_1982_, v_i_boxed_1986_, v_stop_boxed_1987_, v_b_1985_);
lean_dec_ref(v_as_1982_);
return v_res_1988_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1992_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__2));
v___x_1993_ = lean_unsigned_to_nat(62u);
v___x_1994_ = lean_unsigned_to_nat(323u);
v___x_1995_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__1));
v___x_1996_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__0));
v___x_1997_ = l_mkPanicMessageWithDecl(v___x_1996_, v___x_1995_, v___x_1994_, v___x_1993_, v___x_1992_);
return v___x_1997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3(lean_object* v_snd_1998_, lean_object* v___x_1999_, lean_object* v___x_2000_, lean_object* v___x_2001_, lean_object* v___x_2002_, lean_object* v_snd_2003_, lean_object* v___x_2004_, lean_object* v___x_2005_, lean_object* v_e_2006_, lean_object* v___x_2007_, lean_object* v_head_2008_, lean_object* v_fst_2009_, lean_object* v_tail_2010_, uint8_t v___x_2011_, lean_object* v_fs_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2037_; uint8_t v___y_2038_; 
{
struct lean_results_1 _res = l_Lean_Meta_getElimInfo(v___x_2001_, v___x_2002_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2037_ = _res.v0;
v___y_2038_ = _res.v1;
}
if (v___y_2038_ == 0)
{
lean_object* v___y_2039_; uint8_t v___y_2040_; 
lean_inc(v_snd_2003_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_snd_2003_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2039_ = _res.v0;
v___y_2040_ = _res.v1;
}
if (v___y_2040_ == 0)
{
lean_object* v___y_2041_; uint8_t v___y_2042_; 
lean_inc(v___y_2037_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_ElimApp_mkElimApp(v___y_2037_, v___x_2004_, v___y_2039_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2041_ = _res.v0;
v___y_2042_ = _res.v1;
}
if (v___y_2042_ == 0)
{
lean_object* v_elimApp_2043_; lean_object* v_alts_2044_; lean_object* v___y_2046_; uint8_t v___x_2085_; 
v_elimApp_2043_ = lean_ctor_get(v___y_2041_, 0);
lean_inc_ref(v_elimApp_2043_);
v_alts_2044_ = lean_ctor_get(v___y_2041_, 3);
lean_inc_ref(v_alts_2044_);
lean_dec(v___y_2041_);
v___x_2085_ = l_Lean_Expr_isApp(v_elimApp_2043_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_mk_empty_array_with_capacity(v___x_2007_);
v___y_2046_ = v___x_2086_;
goto v___jp_2045_;
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2087_ = l_Lean_Expr_getAppNumArgs(v_elimApp_2043_);
v___x_2088_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2087_, v_elimApp_2043_);
lean_dec(v___x_2087_);
v___y_2046_ = v___x_2088_;
goto v___jp_2045_;
}
v___jp_2045_:
{
lean_object* v_motivePos_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v_motivePos_2047_ = lean_ctor_get(v___y_2037_, 2);
lean_inc(v_motivePos_2047_);
lean_dec(v___y_2037_);
v___x_2048_ = lean_array_get(v___x_2005_, v___y_2046_, v_motivePos_2047_);
lean_dec(v_motivePos_2047_);
lean_dec_ref(v___y_2046_);
v___x_2049_ = l_Lean_Expr_mvarId_x21(v___x_2048_);
lean_dec(v___x_2048_);
v___x_2050_ = l_Lean_Expr_fvarId_x21(v_e_2006_);
v___x_2051_ = lean_mk_empty_array_with_capacity(v___x_2000_);
v___x_2052_ = lean_array_push(v___x_2051_, v___x_2050_);
v___x_2053_ = lean_mk_empty_array_with_capacity(v___x_2007_);
lean_inc(v_snd_2003_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_ElimApp_setMotiveArg(v_snd_2003_, v___x_2049_, v___x_2052_, v___x_2053_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v___y_2056_; uint8_t v___y_2057_; 
lean_dec(v___y_2054_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg(v_snd_2003_, v_elimApp_2043_, v___y_2016_);
v___y_2056_ = _res.v0;
v___y_2057_ = _res.v1;
}
if (v___y_2057_ == 0)
{
lean_object* v___x_2058_; uint8_t v___x_2059_; 
lean_dec(v___y_2056_);
v___x_2058_ = lean_array_get_size(v_alts_2044_);
v___x_2059_ = lean_nat_dec_eq(v___x_2058_, v___x_2000_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; 
lean_dec_ref(v_alts_2044_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v___x_2060_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__3);
return l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4(v___x_2060_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
}
else
{
lean_object* v___x_2063_; lean_object* v_name_2064_; lean_object* v_mvarId_2065_; lean_object* v___y_2066_; uint8_t v___y_2067_; 
v___x_2063_ = lean_array_fget(v_alts_2044_, v___x_2007_);
lean_dec_ref(v_alts_2044_);
v_name_2064_ = lean_ctor_get(v___x_2063_, 0);
lean_inc(v_name_2064_);
v_mvarId_2065_ = lean_ctor_get(v___x_2063_, 2);
lean_inc(v_mvarId_2065_);
lean_dec(v___x_2063_);
{
struct lean_results_1 _res = l_Lean_MVarId_intro(v_mvarId_2065_, v_head_2008_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
if (v___y_2067_ == 0)
{
lean_object* v_fst_2068_; lean_object* v_snd_2069_; lean_object* v___x_2070_; lean_object* v___y_2071_; uint8_t v___y_2072_; 
v_fst_2068_ = lean_ctor_get(v___y_2066_, 0);
lean_inc(v_fst_2068_);
v_snd_2069_ = lean_ctor_get(v___y_2066_, 1);
lean_inc(v_snd_2069_);
lean_dec(v___y_2066_);
v___x_2070_ = lean_array_get_size(v_fst_2009_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_2069_, v___x_2070_, v_tail_2010_, v___x_2011_, v___x_2059_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
if (v___y_2072_ == 0)
{
lean_object* v_fst_2073_; lean_object* v_snd_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; uint8_t v___x_2077_; 
v_fst_2073_ = lean_ctor_get(v___y_2071_, 0);
lean_inc(v_fst_2073_);
v_snd_2074_ = lean_ctor_get(v___y_2071_, 1);
lean_inc(v_snd_2074_);
lean_dec(v___y_2071_);
v___x_2075_ = l_Array_zip___redArg(v_fst_2009_, v_fst_2073_);
lean_dec(v_fst_2073_);
v___x_2076_ = lean_array_get_size(v___x_2075_);
v___x_2077_ = lean_nat_dec_lt(v___x_2007_, v___x_2076_);
if (v___x_2077_ == 0)
{
lean_dec_ref(v___x_2075_);
v___y_2021_ = v_fst_2068_;
v___y_2022_ = v_snd_2074_;
v___y_2023_ = v_name_2064_;
v___y_2024_ = v_fs_2012_;
goto v___jp_2020_;
}
else
{
size_t v___x_2078_; size_t v___x_2079_; lean_object* v___x_2080_; 
v___x_2078_ = ((size_t)0ULL);
v___x_2079_ = lean_usize_of_nat(v___x_2076_);
v___x_2080_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__6(v___x_2075_, v___x_2078_, v___x_2079_, v_fs_2012_);
lean_dec_ref(v___x_2075_);
v___y_2021_ = v_fst_2068_;
v___y_2022_ = v_snd_2074_;
v___y_2023_ = v_name_2064_;
v___y_2024_ = v___x_2080_;
goto v___jp_2020_;
}
}
else
{
uint8_t v_tag_2081_; 
lean_dec(v_fst_2068_);
lean_dec(v_name_2064_);
lean_dec(v_fs_2012_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2081_ = 1;
struct lean_results_1 _res = {v___y_2071_, v_tag_2081_};
return _res;
}
}
else
{
uint8_t v_tag_2082_; 
lean_dec(v_name_2064_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2082_ = 1;
struct lean_results_1 _res = {v___y_2066_, v_tag_2082_};
return _res;
}
}
}
else
{
uint8_t v_tag_2083_; 
lean_dec_ref(v_alts_2044_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2083_ = 1;
struct lean_results_1 _res = {v___y_2056_, v_tag_2083_};
return _res;
}
}
else
{
uint8_t v_tag_2084_; 
lean_dec_ref(v_alts_2044_);
lean_dec_ref(v_elimApp_2043_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec(v_snd_2003_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2084_};
return _res;
}
}
}
else
{
uint8_t v_tag_2089_; 
lean_dec(v___y_2037_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec(v_snd_2003_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2089_ = 1;
struct lean_results_1 _res = {v___y_2041_, v_tag_2089_};
return _res;
}
}
else
{
uint8_t v_tag_2090_; 
lean_dec(v___y_2037_);
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec_ref(v___x_2004_);
lean_dec(v_snd_2003_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2090_ = 1;
struct lean_results_1 _res = {v___y_2039_, v_tag_2090_};
return _res;
}
}
else
{
uint8_t v_tag_2091_; 
lean_dec(v_fs_2012_);
lean_dec(v_tail_2010_);
lean_dec(v_head_2008_);
lean_dec_ref(v___x_2004_);
lean_dec(v_snd_2003_);
lean_dec_ref(v___x_1999_);
lean_dec(v_snd_1998_);
v_tag_2091_ = 1;
struct lean_results_1 _res = {v___y_2037_, v_tag_2091_};
return _res;
}
v___jp_2020_:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; uint8_t v_tag_2036_; 
lean_inc(v___y_2023_);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___y_2023_);
lean_ctor_set(v___x_2025_, 1, v_snd_1998_);
v___x_2026_ = lean_box(0);
v___x_2027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2025_);
lean_ctor_set(v___x_2027_, 1, v___x_2026_);
v___x_2028_ = l_Lean_mkFVar(v___y_2021_);
v___x_2029_ = lean_array_push(v___x_1999_, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2030_, 0, v___y_2022_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
lean_ctor_set(v___x_2030_, 2, v___y_2024_);
v___x_2031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2031_, 0, v___y_2023_);
v___x_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
v___x_2033_ = lean_mk_empty_array_with_capacity(v___x_2000_);
v___x_2034_ = lean_array_push(v___x_2033_, v___x_2032_);
v___x_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2027_);
lean_ctor_set(v___x_2035_, 1, v___x_2034_);
v_tag_2036_ = 0;
struct lean_results_1 _res = {v___x_2035_, v_tag_2036_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_snd_2092_ = _args[0];
lean_object* v___x_2093_ = _args[1];
lean_object* v___x_2094_ = _args[2];
lean_object* v___x_2095_ = _args[3];
lean_object* v___x_2096_ = _args[4];
lean_object* v_snd_2097_ = _args[5];
lean_object* v___x_2098_ = _args[6];
lean_object* v___x_2099_ = _args[7];
lean_object* v_e_2100_ = _args[8];
lean_object* v___x_2101_ = _args[9];
lean_object* v_head_2102_ = _args[10];
lean_object* v_fst_2103_ = _args[11];
lean_object* v_tail_2104_ = _args[12];
lean_object* v___x_2105_ = _args[13];
lean_object* v_fs_2106_ = _args[14];
lean_object* v___y_2107_ = _args[15];
lean_object* v___y_2108_ = _args[16];
lean_object* v___y_2109_ = _args[17];
lean_object* v___y_2110_ = _args[18];
lean_object* v___y_2111_ = _args[19];
lean_object* v___y_2112_ = _args[20];
lean_object* v___y_2113_ = _args[21];
_start:
{
uint8_t v___x_17184__boxed_2114_; lean_object* v_res_2115_; 
v___x_17184__boxed_2114_ = lean_unbox(v___x_2105_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3(v_snd_2092_, v___x_2093_, v___x_2094_, v___x_2095_, v___x_2096_, v_snd_2097_, v___x_2098_, v___x_2099_, v_e_2100_, v___x_2101_, v_head_2102_, v_fst_2103_, v_tail_2104_, v___x_17184__boxed_2114_, v_fs_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
v_res_2115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2115_, 0, _res.v0);
}
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
lean_dec_ref(v_fst_2103_);
lean_dec(v___x_2101_);
lean_dec_ref(v_e_2100_);
lean_dec_ref(v___x_2099_);
lean_dec(v___x_2094_);
return v_res_2115_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0(void){
_start:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2116_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__2));
v___x_2117_ = lean_unsigned_to_nat(76u);
v___x_2118_ = lean_unsigned_to_nat(315u);
v___x_2119_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__1));
v___x_2120_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___closed__0));
v___x_2121_ = l_mkPanicMessageWithDecl(v___x_2120_, v___x_2119_, v___x_2118_, v___x_2117_, v___x_2116_);
return v___x_2121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4(uint8_t v___x_2129_, lean_object* v_e_2130_, lean_object* v___x_2131_, lean_object* v_g_2132_, lean_object* v___x_2133_, lean_object* v_fs_2134_, lean_object* v_pat_2135_, lean_object* v_____r_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_){
_start:
{
lean_object* v___y_2149_; uint8_t v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2180_; lean_object* v___x_2186_; 
v___x_2186_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asAlts(v_pat_2135_);
if (!lean_is_scalar(v___x_2186_))
{
lean_object* v_head_2188_; 
v_head_2188_ = lean_ctor_get(v___x_2186_, 0);
lean_inc(v_head_2188_);
lean_dec_ref_known(v___x_2186_, 2);
v___y_2180_ = v_head_2188_;
goto v___jp_2179_;
}
else
{
lean_object* v___x_2187_; 
v___x_2187_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__2));
v___y_2180_ = v___x_2187_;
goto v___jp_2179_;
}
v___jp_2144_:
{
lean_object* v___x_2145_; 
v___x_2145_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__0);
return l_panic___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__4(v___x_2145_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
}
v___jp_2148_:
{
uint8_t v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v_fst_2160_; 
v___x_2152_ = 0;
v___x_2153_ = lean_unsigned_to_nat(0u);
v___x_2154_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__1));
v___x_2155_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1, v___x_2152_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 1, v___x_2129_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 2, v___x_2129_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 3, v___x_2129_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 4, v___x_2129_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 5, v___x_2129_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1 + 6, v___x_2129_);
v___x_2156_ = lean_unsigned_to_nat(1u);
v___x_2157_ = lean_mk_empty_array_with_capacity(v___x_2156_);
lean_inc_ref(v___x_2157_);
v___x_2158_ = lean_array_push(v___x_2157_, v___x_2155_);
v___x_2159_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v___y_2151_, v___x_2158_, v___y_2150_, v___x_2153_, v___y_2149_);
lean_dec_ref(v___x_2158_);
v_fst_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_fst_2160_);
if (lean_obj_tag(v_fst_2160_) == 1)
{
lean_object* v_tail_2161_; 
v_tail_2161_ = lean_ctor_get(v_fst_2160_, 1);
lean_inc(v_tail_2161_);
if (lean_obj_tag(v_tail_2161_) == 0)
{
lean_object* v_snd_2162_; lean_object* v_head_2163_; lean_object* v___x_2164_; lean_object* v___y_2165_; uint8_t v___y_2166_; 
v_snd_2162_ = lean_ctor_get(v___x_2159_, 1);
lean_inc(v_snd_2162_);
lean_dec_ref(v___x_2159_);
v_head_2163_ = lean_ctor_get(v_fst_2160_, 0);
lean_inc(v_head_2163_);
lean_dec_ref_known(v_fst_2160_, 2);
lean_inc_ref(v_e_2130_);
lean_inc_ref(v___x_2157_);
v___x_2164_ = lean_array_push(v___x_2157_, v_e_2130_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarsToGeneralize(v___x_2164_, v___x_2131_, v___x_2129_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
v___y_2165_ = _res.v0;
v___y_2166_ = _res.v1;
}
if (v___y_2166_ == 0)
{
lean_object* v___y_2167_; uint8_t v___y_2168_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_g_2132_, v___y_2165_, v___x_2129_, v___x_2129_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
v___y_2167_ = _res.v0;
v___y_2168_ = _res.v1;
}
if (v___y_2168_ == 0)
{
lean_object* v_fst_2169_; lean_object* v_snd_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___f_2174_; 
v_fst_2169_ = lean_ctor_get(v___y_2167_, 0);
lean_inc(v_fst_2169_);
v_snd_2170_ = lean_ctor_get(v___y_2167_, 1);
lean_inc_n(v_snd_2170_, 2);
lean_dec(v___y_2167_);
v___x_2171_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__4));
v___x_2172_ = lean_box(0);
v___x_2173_ = lean_box(v___x_2129_);
v___f_2174_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__3___boxed), 22, 15);
lean_closure_set(v___f_2174_, 0, v_snd_2162_);
lean_closure_set(v___f_2174_, 1, v___x_2157_);
lean_closure_set(v___f_2174_, 2, v___x_2156_);
lean_closure_set(v___f_2174_, 3, v___x_2171_);
lean_closure_set(v___f_2174_, 4, v___x_2172_);
lean_closure_set(v___f_2174_, 5, v_snd_2170_);
lean_closure_set(v___f_2174_, 6, v___x_2164_);
lean_closure_set(v___f_2174_, 7, v___x_2133_);
lean_closure_set(v___f_2174_, 8, v_e_2130_);
lean_closure_set(v___f_2174_, 9, v___x_2153_);
lean_closure_set(v___f_2174_, 10, v_head_2163_);
lean_closure_set(v___f_2174_, 11, v_fst_2169_);
lean_closure_set(v___f_2174_, 12, v_tail_2161_);
lean_closure_set(v___f_2174_, 13, v___x_2173_);
lean_closure_set(v___f_2174_, 14, v_fs_2134_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v_snd_2170_, v___f_2174_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
}
else
{
uint8_t v_tag_2177_; 
lean_dec_ref(v___x_2164_);
lean_dec(v_head_2163_);
lean_dec(v_snd_2162_);
lean_dec_ref(v___x_2157_);
lean_dec(v_fs_2134_);
lean_dec_ref(v___x_2133_);
lean_dec_ref(v_e_2130_);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v___y_2167_, v_tag_2177_};
return _res;
}
}
else
{
uint8_t v_tag_2178_; 
lean_dec_ref(v___x_2164_);
lean_dec(v_head_2163_);
lean_dec(v_snd_2162_);
lean_dec_ref(v___x_2157_);
lean_dec(v_fs_2134_);
lean_dec_ref(v___x_2133_);
lean_dec(v_g_2132_);
lean_dec_ref(v_e_2130_);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2165_, v_tag_2178_};
return _res;
}
}
else
{
lean_dec(v_tail_2161_);
lean_dec_ref_known(v_fst_2160_, 2);
lean_dec_ref(v___x_2159_);
lean_dec_ref(v___x_2157_);
lean_dec(v_fs_2134_);
lean_dec_ref(v___x_2133_);
lean_dec(v_g_2132_);
lean_dec(v___x_2131_);
lean_dec_ref(v_e_2130_);
goto v___jp_2144_;
}
}
else
{
lean_dec(v_fst_2160_);
lean_dec_ref(v___x_2159_);
lean_dec_ref(v___x_2157_);
lean_dec(v_fs_2134_);
lean_dec_ref(v___x_2133_);
lean_dec(v_g_2132_);
lean_dec(v___x_2131_);
lean_dec_ref(v_e_2130_);
goto v___jp_2144_;
}
}
v___jp_2179_:
{
lean_object* v___x_2181_; lean_object* v_fst_2182_; lean_object* v_snd_2183_; lean_object* v_ref_2184_; uint8_t v___x_2185_; 
lean_inc_ref(v___y_2180_);
v___x_2181_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(v___y_2180_);
v_fst_2182_ = lean_ctor_get(v___x_2181_, 0);
lean_inc(v_fst_2182_);
v_snd_2183_ = lean_ctor_get(v___x_2181_, 1);
lean_inc(v_snd_2183_);
lean_dec_ref(v___x_2181_);
v_ref_2184_ = lean_ctor_get(v___y_2180_, 0);
lean_inc(v_ref_2184_);
lean_dec_ref(v___y_2180_);
v___x_2185_ = lean_unbox(v_fst_2182_);
lean_dec(v_fst_2182_);
v___y_2149_ = v_snd_2183_;
v___y_2150_ = v___x_2185_;
v___y_2151_ = v_ref_2184_;
goto v___jp_2148_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___boxed(lean_object* v___x_2189_, lean_object* v_e_2190_, lean_object* v___x_2191_, lean_object* v_g_2192_, lean_object* v___x_2193_, lean_object* v_fs_2194_, lean_object* v_pat_2195_, lean_object* v_____r_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
uint8_t v___x_17425__boxed_2204_; lean_object* v_res_2205_; 
v___x_17425__boxed_2204_ = lean_unbox(v___x_2189_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4(v___x_17425__boxed_2204_, v_e_2190_, v___x_2191_, v_g_2192_, v___x_2193_, v_fs_2194_, v_pat_2195_, v_____r_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_);
v_res_2205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2205_, 0, _res.v0);
}
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec_ref(v___y_2199_);
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0___boxed(lean_object* v_tail_2206_, lean_object* v_cont_2207_, lean_object* v_g_2208_, lean_object* v_fs_2209_, lean_object* v_clears_2210_, lean_object* v_a_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_){
_start:
{
lean_object* v_res_2219_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0(v_tail_2206_, v_cont_2207_, v_g_2208_, v_fs_2209_, v_clears_2210_, v_a_2211_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_);
v_res_2219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2219_, 0, _res.v0);
}
lean_dec(v___y_2217_);
lean_dec_ref(v___y_2216_);
lean_dec(v___y_2215_);
lean_dec_ref(v___y_2214_);
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
return v_res_2219_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2(lean_object* v_e_2221_, lean_object* v_g_2222_, lean_object* v_fs_2223_, lean_object* v_clears_2224_, lean_object* v_a_2225_, lean_object* v_cont_2226_, lean_object* v_ref_2227_, lean_object* v_p_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; 
v___x_2236_ = lean_box(0);
lean_inc_ref(v_e_2221_);
v___x_2237_ = l_Lean_Expr_mdata___override(v___x_2236_, v_e_2221_);
v___x_2238_ = lean_box(0);
v___x_2239_ = lean_box(0);
v___x_2240_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ref_2227_, v___x_2237_, v___x_2238_, v___x_2238_, v___x_2239_, v___x_2240_, v___x_2240_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v___y_2241_ = _res.v0;
v___y_2242_ = _res.v1;
}
if (v___y_2242_ == 0)
{
lean_object* v___y_2243_; uint8_t v___y_2244_; 
lean_dec(v___y_2241_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_g_2222_, v_fs_2223_, v_clears_2224_, v_e_2221_, v_a_2225_, v_p_2228_, v_cont_2226_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v___y_2243_ = _res.v0;
v___y_2244_ = _res.v1;
}
lean_dec_ref(v_e_2221_);
struct lean_results_1 _res = {v___y_2243_, v___y_2244_};
return _res;
}
else
{
uint8_t v_tag_2245_; 
lean_dec_ref(v_p_2228_);
lean_dec_ref(v_cont_2226_);
lean_dec(v_a_2225_);
lean_dec_ref(v_clears_2224_);
lean_dec(v_fs_2223_);
lean_dec(v_g_2222_);
lean_dec_ref(v_e_2221_);
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2241_, v_tag_2245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2___boxed(lean_object* v_e_2246_, lean_object* v_g_2247_, lean_object* v_fs_2248_, lean_object* v_clears_2249_, lean_object* v_a_2250_, lean_object* v_cont_2251_, lean_object* v_ref_2252_, lean_object* v_p_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
lean_object* v_res_2261_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2(v_e_2246_, v_g_2247_, v_fs_2248_, v_clears_2249_, v_a_2250_, v_cont_2251_, v_ref_2252_, v_p_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_);
v_res_2261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2261_, 0, _res.v0);
}
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
return v_res_2261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg(lean_object* v_fs_2265_, lean_object* v_clears_2266_, lean_object* v_cont_2267_, lean_object* v_a_2268_, lean_object* v_goal_2269_, lean_object* v_ctorName_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_){
_start:
{
if (!lean_is_scalar(v_a_2271_))
{
lean_object* v_head_2281_; lean_object* v_tail_2282_; lean_object* v_fst_2283_; lean_object* v_snd_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2307_; 
v_head_2281_ = lean_ctor_get(v_a_2271_, 0);
lean_inc(v_head_2281_);
v_tail_2282_ = lean_ctor_get(v_a_2271_, 1);
lean_inc(v_tail_2282_);
lean_dec_ref_known(v_a_2271_, 2);
v_fst_2283_ = lean_ctor_get(v_head_2281_, 0);
v_snd_2284_ = lean_ctor_get(v_head_2281_, 1);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_head_2281_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2286_ = v_head_2281_;
v_isShared_2287_ = v_isSharedCheck_2307_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_snd_2284_);
lean_inc(v_fst_2283_);
lean_dec(v_head_2281_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2307_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; uint8_t v___x_2289_; 
v___x_2288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2288_, 0, v_fst_2283_);
v___x_2289_ = l_instBEqOption_beq___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align_spec__0(v___x_2288_, v_ctorName_2270_);
lean_dec_ref_known(v___x_2288_, 1);
if (v___x_2289_ == 0)
{
lean_del_object(v___x_2286_);
lean_dec(v_snd_2284_);
v_a_2271_ = v_tail_2282_;
goto _start;
}
else
{
lean_object* v_mvarId_2292_; lean_object* v_fields_2293_; lean_object* v_subst_2294_; lean_object* v___f_2295_; lean_object* v_fs_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___y_2300_; uint8_t v___y_2301_; 
v_mvarId_2292_ = lean_ctor_get(v_goal_2269_, 0);
lean_inc(v_mvarId_2292_);
v_fields_2293_ = lean_ctor_get(v_goal_2269_, 1);
lean_inc_ref(v_fields_2293_);
v_subst_2294_ = lean_ctor_get(v_goal_2269_, 2);
lean_inc(v_subst_2294_);
lean_dec_ref(v_goal_2269_);
v___f_2295_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__0));
v_fs_2296_ = l_Lean_Meta_FVarSubst_append(v_fs_2265_, v_subst_2294_);
v___x_2297_ = lean_array_to_list(v_fields_2293_);
v___x_2298_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___closed__1));
v___x_2299_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_2295_, v_snd_2284_, v___x_2297_, v___x_2298_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(v_mvarId_2292_, v_fs_2296_, v_clears_2266_, v_a_2268_, v___x_2299_, v_cont_2267_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
v___y_2300_ = _res.v0;
v___y_2301_ = _res.v1;
}
if (v___y_2301_ == 0)
{
lean_object* v___x_2303_; 
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 1, v___y_2300_);
lean_ctor_set(v___x_2286_, 0, v_tail_2282_);
v___x_2303_ = v___x_2286_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_tail_2282_);
lean_ctor_set(v_reuseFailAlloc_2305_, 1, v___y_2300_);
v___x_2303_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
uint8_t v_tag_2304_; 
v_tag_2304_ = 0;
struct lean_results_1 _res = {v___x_2303_, v_tag_2304_};
return _res;
}
}
else
{
uint8_t v_tag_2306_; 
lean_del_object(v___x_2286_);
lean_dec(v_tail_2282_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2300_, v_tag_2306_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2279_; uint8_t v_tag_2280_; 
lean_dec_ref(v_goal_2269_);
lean_dec_ref(v_cont_2267_);
lean_dec_ref(v_clears_2266_);
lean_dec(v_fs_2265_);
v___x_2279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2279_, 0, v_a_2271_);
lean_ctor_set(v___x_2279_, 1, v_a_2268_);
v_tag_2280_ = 0;
struct lean_results_1 _res = {v___x_2279_, v_tag_2280_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg(lean_object* v_fs_2308_, lean_object* v_clears_2309_, lean_object* v_cont_2310_, lean_object* v_as_2311_, size_t v_i_2312_, size_t v_stop_2313_, lean_object* v_b_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
uint8_t v___x_2322_; 
v___x_2322_ = lean_usize_dec_eq(v_i_2312_, v_stop_2313_);
if (v___x_2322_ == 0)
{
lean_object* v_fst_2323_; lean_object* v_snd_2324_; lean_object* v___x_2325_; lean_object* v_toInductionSubgoal_2326_; lean_object* v_ctorName_2327_; lean_object* v___y_2328_; uint8_t v___y_2329_; 
v_fst_2323_ = lean_ctor_get(v_b_2314_, 0);
lean_inc(v_fst_2323_);
v_snd_2324_ = lean_ctor_get(v_b_2314_, 1);
lean_inc(v_snd_2324_);
lean_dec_ref(v_b_2314_);
v___x_2325_ = lean_array_uget_borrowed(v_as_2311_, v_i_2312_);
v_toInductionSubgoal_2326_ = lean_ctor_get(v___x_2325_, 0);
v_ctorName_2327_ = lean_ctor_get(v___x_2325_, 1);
lean_inc_ref(v_toInductionSubgoal_2326_);
lean_inc_ref(v_cont_2310_);
lean_inc_ref(v_clears_2309_);
lean_inc(v_fs_2308_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg(v_fs_2308_, v_clears_2309_, v_cont_2310_, v_snd_2324_, v_toInductionSubgoal_2326_, v_ctorName_2327_, v_fst_2323_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
v___y_2328_ = _res.v0;
v___y_2329_ = _res.v1;
}
if (v___y_2329_ == 0)
{
size_t v___x_2330_; size_t v___x_2331_; 
v___x_2330_ = ((size_t)1ULL);
v___x_2331_ = lean_usize_add(v_i_2312_, v___x_2330_);
v_i_2312_ = v___x_2331_;
v_b_2314_ = v___y_2328_;
goto _start;
}
else
{
lean_dec_ref(v_cont_2310_);
lean_dec_ref(v_clears_2309_);
lean_dec(v_fs_2308_);
struct lean_results_1 _res = {v___y_2328_, v___y_2329_};
return _res;
}
}
else
{
uint8_t v_tag_2334_; 
lean_dec_ref(v_cont_2310_);
lean_dec_ref(v_clears_2309_);
lean_dec(v_fs_2308_);
v_tag_2334_ = 0;
struct lean_results_1 _res = {v_b_2314_, v_tag_2334_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6(lean_object* v_a_2337_, lean_object* v_fs_2338_, lean_object* v_clears_2339_, lean_object* v_cont_2340_, lean_object* v_e_2341_, lean_object* v___x_2342_, lean_object* v_g_2343_, lean_object* v___x_2344_, lean_object* v_pat_2345_, lean_object* v___y_2346_, lean_object* v_asFVar_2347_, lean_object* v_x_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_fst_2357_; lean_object* v_snd_2358_; lean_object* v___y_2372_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; uint8_t v___x_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
v___x_2378_ = lean_box(0);
lean_inc_ref(v_e_2341_);
v___x_2379_ = l_Lean_Expr_mdata___override(v___x_2378_, v_e_2341_);
v___x_2380_ = lean_box(0);
v___x_2381_ = lean_box(0);
v___x_2382_ = 0;
lean_inc(v___y_2346_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v___y_2346_, v___x_2379_, v___x_2380_, v___x_2380_, v___x_2381_, v___x_2382_, v___x_2382_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
lean_object* v___x_2385_; 
lean_dec(v___y_2383_);
lean_inc(v___y_2354_);
lean_inc_ref(v___y_2353_);
lean_inc(v___y_2352_);
lean_inc_ref(v___y_2351_);
lean_inc_ref(v_e_2341_);
v___x_2385_ = lean_apply_6(v_asFVar_2347_, v_e_2341_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, lean_box(0));
if (lean_ptr_tag(v___x_2385_) == 0)
{
lean_object* v___y_2386_; uint8_t v___y_2387_; 
lean_dec_ref_known(v___x_2385_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(v___x_2382_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
lean_object* v___x_2388_; 
lean_dec(v___y_2386_);
lean_inc_ref(v_e_2341_);
v___x_2388_ = lean_infer_type(v_e_2341_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
if (lean_ptr_tag(v___x_2388_) == 0)
{
lean_object* v_a_2389_; lean_object* v___y_2390_; uint8_t v___y_2391_; 
v_a_2389_ = lean_ctor_get(v___x_2388_, 0);
lean_inc(v_a_2389_);
lean_dec_ref_known(v___x_2388_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_2389_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
if (v___y_2391_ == 0)
{
lean_object* v___x_2392_; 
v___x_2392_ = l_Lean_Expr_getAppFn(v___y_2390_);
if (lean_ptr_tag(v___x_2392_) == 4)
{
lean_object* v_declName_2393_; lean_object* v___x_2394_; lean_object* v_env_2395_; lean_object* v___x_2396_; 
v_declName_2393_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_declName_2393_);
lean_dec_ref_known(v___x_2392_, 2);
v___x_2394_ = lean_st_ref_get(v___y_2354_);
v_env_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc_ref(v_env_2395_);
lean_dec(v___x_2394_);
v___x_2396_ = l_Lean_Environment_find_x3f(v_env_2395_, v_declName_2393_, v___x_2382_);
lean_dec(v_declName_2393_);
lean_dec_ref(v_env_2395_);
if (!lean_is_scalar(v___x_2396_))
{
lean_object* v_val_2399_; 
v_val_2399_ = lean_ctor_get(v___x_2396_, 0);
lean_inc(v_val_2399_);
lean_dec_ref_known(v___x_2396_, 1);
switch(lean_obj_tag(v_val_2399_))
{
case 4:
{
lean_object* v_val_2400_; uint8_t v_kind_2401_; 
lean_dec(v___y_2346_);
v_val_2400_ = lean_ctor_get(v_val_2399_, 0);
lean_inc_ref(v_val_2400_);
lean_dec_ref_known(v_val_2399_, 1);
v_kind_2401_ = lean_ctor_get_uint8(v_val_2400_, sizeof(void*)*1);
lean_dec_ref(v_val_2400_);
if (v_kind_2401_ == 0)
{
lean_object* v___x_2402_; lean_object* v___x_2403_; 
lean_dec(v___y_2390_);
v___x_2402_ = lean_box(0);
lean_inc(v_fs_2338_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4(v___x_2382_, v_e_2341_, v___x_2342_, v_g_2343_, v___x_2344_, v_fs_2338_, v_pat_2345_, v___x_2402_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___x_2403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2403_, 0, _res.v0);
}
v___y_2372_ = v___x_2403_;
goto v___jp_2371_;
}
else
{
lean_object* v___x_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; 
v___x_2404_ = lean_box(0);
lean_inc_ref(v_e_2341_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(v_e_2341_, v___y_2390_, lean_box(0), v___x_2404_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
lean_object* v___x_2407_; 
lean_inc(v_fs_2338_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4(v___x_2382_, v_e_2341_, v___x_2342_, v_g_2343_, v___x_2344_, v_fs_2338_, v_pat_2345_, v___y_2405_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___x_2407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2407_, 0, _res.v0);
}
v___y_2372_ = v___x_2407_;
goto v___jp_2371_;
}
else
{
uint8_t v_tag_2408_; 
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2405_, v_tag_2408_};
return _res;
}
}
}
case 5:
{
lean_object* v_val_2409_; lean_object* v_numParams_2410_; lean_object* v_ctors_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___y_2414_; uint8_t v___y_2415_; 
lean_dec(v___y_2390_);
lean_dec_ref(v___x_2344_);
lean_dec(v___x_2342_);
v_val_2409_ = lean_ctor_get(v_val_2399_, 0);
lean_inc_ref(v_val_2409_);
lean_dec_ref_known(v_val_2399_, 1);
v_numParams_2410_ = lean_ctor_get(v_val_2409_, 1);
lean_inc(v_numParams_2410_);
v_ctors_2411_ = lean_ctor_get(v_val_2409_, 4);
lean_inc(v_ctors_2411_);
lean_dec_ref(v_val_2409_);
v___x_2412_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___closed__0));
v___x_2413_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asAlts(v_pat_2345_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors(v___y_2346_, v_numParams_2410_, v___x_2412_, v_ctors_2411_, v___x_2413_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2414_ = _res.v0;
v___y_2415_ = _res.v1;
}
lean_dec(v_numParams_2410_);
if (v___y_2415_ == 0)
{
lean_object* v_fst_2416_; lean_object* v_snd_2417_; lean_object* v___x_2418_; uint8_t v___x_2419_; lean_object* v___y_2420_; uint8_t v___y_2421_; 
v_fst_2416_ = lean_ctor_get(v___y_2414_, 0);
lean_inc(v_fst_2416_);
v_snd_2417_ = lean_ctor_get(v___y_2414_, 1);
lean_inc(v_snd_2417_);
lean_dec(v___y_2414_);
v___x_2418_ = l_Lean_Expr_fvarId_x21(v_e_2341_);
lean_dec_ref(v_e_2341_);
v___x_2419_ = 1;
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_g_2343_, v___x_2418_, v_fst_2416_, v___x_2419_, v___x_2380_, v___x_2419_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2420_ = _res.v0;
v___y_2421_ = _res.v1;
}
if (v___y_2421_ == 0)
{
v_fst_2357_ = v_snd_2417_;
v_snd_2358_ = v___y_2420_;
goto v___jp_2356_;
}
else
{
uint8_t v_tag_2422_; 
lean_dec(v_snd_2417_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2422_ = 1;
struct lean_results_1 _res = {v___y_2420_, v_tag_2422_};
return _res;
}
}
else
{
uint8_t v_tag_2423_; 
lean_dec(v_g_2343_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2423_ = 1;
struct lean_results_1 _res = {v___y_2414_, v_tag_2423_};
return _res;
}
}
default: 
{
lean_object* v___x_2424_; lean_object* v___x_2425_; 
lean_dec(v_val_2399_);
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
v___x_2424_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(v_e_2341_, v___y_2390_, lean_box(0), v___x_2424_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___x_2425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2425_, 0, _res.v0);
}
v___y_2372_ = v___x_2425_;
goto v___jp_2371_;
}
}
}
else
{
lean_object* v___x_2397_; lean_object* v___x_2398_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
v___x_2397_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(v_e_2341_, v___y_2390_, lean_box(0), v___x_2397_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___x_2398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2398_, 0, _res.v0);
}
v___y_2372_ = v___x_2398_;
goto v___jp_2371_;
}
}
else
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
lean_dec_ref(v___x_2392_);
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
v___x_2426_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__5(v_e_2341_, v___y_2390_, lean_box(0), v___x_2426_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___x_2427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2427_, 0, _res.v0);
}
v___y_2372_ = v___x_2427_;
goto v___jp_2371_;
}
}
else
{
uint8_t v_tag_2428_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2428_ = 1;
struct lean_results_1 _res = {v___y_2390_, v_tag_2428_};
return _res;
}
}
else
{
lean_object* v_a_2429_; uint8_t v_tag_2430_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_a_2429_ = lean_ctor_get(v___x_2388_, 0);
lean_inc(v_a_2429_);
lean_dec_ref_known(v___x_2388_, 1);
v_tag_2430_ = 1;
struct lean_results_1 _res = {v_a_2429_, v_tag_2430_};
return _res;
}
}
else
{
uint8_t v_tag_2431_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2431_ = 1;
struct lean_results_1 _res = {v___y_2386_, v_tag_2431_};
return _res;
}
}
else
{
lean_object* v_a_2432_; uint8_t v_tag_2433_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_a_2432_ = lean_ctor_get(v___x_2385_, 0);
lean_inc(v_a_2432_);
lean_dec_ref_known(v___x_2385_, 1);
v_tag_2433_ = 1;
struct lean_results_1 _res = {v_a_2432_, v_tag_2433_};
return _res;
}
}
else
{
uint8_t v_tag_2434_; 
lean_dec_ref(v_asFVar_2347_);
lean_dec(v___y_2346_);
lean_dec_ref(v_pat_2345_);
lean_dec_ref(v___x_2344_);
lean_dec(v_g_2343_);
lean_dec(v___x_2342_);
lean_dec_ref(v_e_2341_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_tag_2434_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2434_};
return _res;
}
v___jp_2356_:
{
lean_object* v___x_2359_; lean_object* v___x_2360_; uint8_t v___x_2361_; 
v___x_2359_ = lean_unsigned_to_nat(0u);
v___x_2360_ = lean_array_get_size(v_snd_2358_);
v___x_2361_ = lean_nat_dec_lt(v___x_2359_, v___x_2360_);
if (v___x_2361_ == 0)
{
uint8_t v_tag_2362_; 
lean_dec_ref(v_snd_2358_);
lean_dec(v_fst_2357_);
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v_a_2337_, v_tag_2362_};
return _res;
}
else
{
lean_object* v___x_2363_; size_t v___x_2364_; size_t v___x_2365_; lean_object* v___y_2366_; uint8_t v___y_2367_; 
v___x_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2363_, 0, v_fst_2357_);
lean_ctor_set(v___x_2363_, 1, v_a_2337_);
v___x_2364_ = ((size_t)0ULL);
v___x_2365_ = lean_usize_of_nat(v___x_2360_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg(v_fs_2338_, v_clears_2339_, v_cont_2340_, v_snd_2358_, v___x_2364_, v___x_2365_, v___x_2363_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2366_ = _res.v0;
v___y_2367_ = _res.v1;
}
lean_dec_ref(v_snd_2358_);
if (v___y_2367_ == 0)
{
lean_object* v_snd_2368_; uint8_t v_tag_2369_; 
v_snd_2368_ = lean_ctor_get(v___y_2366_, 1);
lean_inc(v_snd_2368_);
lean_dec(v___y_2366_);
v_tag_2369_ = 0;
struct lean_results_1 _res = {v_snd_2368_, v_tag_2369_};
return _res;
}
else
{
uint8_t v_tag_2370_; 
v_tag_2370_ = 1;
struct lean_results_1 _res = {v___y_2366_, v_tag_2370_};
return _res;
}
}
}
v___jp_2371_:
{
if (lean_ptr_tag(v___y_2372_) == 0)
{
lean_object* v_a_2373_; lean_object* v_fst_2374_; lean_object* v_snd_2375_; 
v_a_2373_ = lean_ctor_get(v___y_2372_, 0);
lean_inc(v_a_2373_);
lean_dec_ref_known(v___y_2372_, 1);
v_fst_2374_ = lean_ctor_get(v_a_2373_, 0);
lean_inc(v_fst_2374_);
v_snd_2375_ = lean_ctor_get(v_a_2373_, 1);
lean_inc(v_snd_2375_);
lean_dec(v_a_2373_);
v_fst_2357_ = v_fst_2374_;
v_snd_2358_ = v_snd_2375_;
goto v___jp_2356_;
}
else
{
lean_object* v_a_2376_; uint8_t v_tag_2377_; 
lean_dec_ref(v_cont_2340_);
lean_dec_ref(v_clears_2339_);
lean_dec(v_fs_2338_);
lean_dec(v_a_2337_);
v_a_2376_ = lean_ctor_get(v___y_2372_, 0);
lean_inc(v_a_2376_);
lean_dec_ref_known(v___y_2372_, 1);
v_tag_2377_ = 1;
struct lean_results_1 _res = {v_a_2376_, v_tag_2377_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_a_2435_ = _args[0];
lean_object* v_fs_2436_ = _args[1];
lean_object* v_clears_2437_ = _args[2];
lean_object* v_cont_2438_ = _args[3];
lean_object* v_e_2439_ = _args[4];
lean_object* v___x_2440_ = _args[5];
lean_object* v_g_2441_ = _args[6];
lean_object* v___x_2442_ = _args[7];
lean_object* v_pat_2443_ = _args[8];
lean_object* v___y_2444_ = _args[9];
lean_object* v_asFVar_2445_ = _args[10];
lean_object* v_x_2446_ = _args[11];
lean_object* v___y_2447_ = _args[12];
lean_object* v___y_2448_ = _args[13];
lean_object* v___y_2449_ = _args[14];
lean_object* v___y_2450_ = _args[15];
lean_object* v___y_2451_ = _args[16];
lean_object* v___y_2452_ = _args[17];
lean_object* v___y_2453_ = _args[18];
_start:
{
lean_object* v_res_2454_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6(v_a_2435_, v_fs_2436_, v_clears_2437_, v_cont_2438_, v_e_2439_, v___x_2440_, v_g_2441_, v___x_2442_, v_pat_2443_, v___y_2444_, v_asFVar_2445_, v_x_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
lean_dec(v___y_2448_);
lean_dec_ref(v___y_2447_);
lean_dec_ref(v_x_2446_);
return v_res_2454_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7(lean_object* v_pat_2462_, lean_object* v___f_2463_, lean_object* v_e_2464_, lean_object* v_asFVar_2465_, lean_object* v_g_2466_, lean_object* v_fs_2467_, lean_object* v_cont_2468_, lean_object* v_clears_2469_, lean_object* v_a_2470_, lean_object* v___f_2471_, lean_object* v___f_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_){
_start:
{
switch(lean_ptr_tag(v_pat_2462_))
{
case 1:
{
lean_object* v_a_2480_; 
lean_dec_ref(v___f_2472_);
lean_dec_ref(v___f_2471_);
v_a_2480_ = lean_ctor_get(v_pat_2462_, 1);
lean_inc(v_a_2480_);
if (lean_obj_tag(v_a_2480_) == 1)
{
lean_object* v_pre_2481_; 
v_pre_2481_ = lean_ctor_get(v_a_2480_, 0);
if (lean_obj_tag(v_pre_2481_) == 0)
{
lean_object* v_ref_2482_; lean_object* v_str_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v_ref_2482_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2482_);
lean_dec_ref_known(v_pat_2462_, 2);
v_str_2483_ = lean_ctor_get(v_a_2480_, 1);
v___x_2484_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f___closed__0));
v___x_2485_ = lean_string_dec_eq(v_str_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2486_ = lean_apply_9(v___f_2463_, v_ref_2482_, v_a_2480_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2486_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2486_);
lean_dec_ref(v___x_2486_);
return _res;
}
else
{
uint8_t v___x_2487_; lean_object* v___y_2488_; uint8_t v___y_2489_; 
lean_inc(v_pre_2481_);
lean_dec_ref_known(v_a_2480_, 2);
lean_dec_ref(v___f_2463_);
v___x_2487_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(v___x_2487_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___y_2493_; uint8_t v___y_2494_; 
lean_dec(v___y_2488_);
v___x_2490_ = lean_box(0);
lean_inc_ref(v_e_2464_);
v___x_2491_ = l_Lean_Expr_mdata___override(v___x_2490_, v_e_2464_);
v___x_2492_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ref_2482_, v___x_2491_, v___x_2492_, v___x_2492_, v_pre_2481_, v___x_2487_, v___x_2487_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2493_ = _res.v0;
v___y_2494_ = _res.v1;
}
if (v___y_2494_ == 0)
{
lean_object* v___x_2495_; 
lean_dec(v___y_2493_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
v___x_2495_ = lean_apply_6(v_asFVar_2465_, v_e_2464_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
if (lean_ptr_tag(v___x_2495_) == 0)
{
lean_object* v_a_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
v_a_2496_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_a_2496_);
lean_dec_ref_known(v___x_2495_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_g_2466_, v_a_2496_, v_fs_2467_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
lean_object* v_fst_2499_; lean_object* v_snd_2500_; lean_object* v___x_2501_; 
v_fst_2499_ = lean_ctor_get(v___y_2497_, 0);
lean_inc(v_fst_2499_);
v_snd_2500_ = lean_ctor_get(v___y_2497_, 1);
lean_inc(v_snd_2500_);
lean_dec(v___y_2497_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2501_ = lean_apply_11(v_cont_2468_, v_snd_2500_, v_fst_2499_, v_clears_2469_, v_a_2470_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2501_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2501_);
lean_dec_ref(v___x_2501_);
return _res;
}
else
{
uint8_t v_tag_2502_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
v_tag_2502_ = 1;
struct lean_results_1 _res = {v___y_2497_, v_tag_2502_};
return _res;
}
}
else
{
lean_object* v_a_2503_; uint8_t v_tag_2504_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
v_a_2503_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2495_, 1);
v_tag_2504_ = 1;
struct lean_results_1 _res = {v_a_2503_, v_tag_2504_};
return _res;
}
}
else
{
uint8_t v_tag_2505_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
v_tag_2505_ = 1;
struct lean_results_1 _res = {v___y_2493_, v_tag_2505_};
return _res;
}
}
else
{
uint8_t v_tag_2506_; 
lean_dec(v_ref_2482_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
v_tag_2506_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2506_};
return _res;
}
}
}
else
{
lean_object* v_ref_2507_; lean_object* v___x_2508_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
v_ref_2507_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2507_);
lean_dec_ref_known(v_pat_2462_, 2);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2508_ = lean_apply_9(v___f_2463_, v_ref_2507_, v_a_2480_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2508_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2508_);
lean_dec_ref(v___x_2508_);
return _res;
}
}
else
{
lean_object* v_ref_2509_; lean_object* v___x_2510_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
v_ref_2509_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2509_);
lean_dec_ref_known(v_pat_2462_, 2);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2510_ = lean_apply_9(v___f_2463_, v_ref_2509_, v_a_2480_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2510_);
lean_dec_ref(v___x_2510_);
return _res;
}
}
case 2:
{
lean_object* v_ref_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___y_2517_; uint8_t v___y_2518_; 
lean_dec_ref(v___f_2472_);
lean_dec_ref(v___f_2471_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v___f_2463_);
v_ref_2511_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2511_);
lean_dec_ref_known(v_pat_2462_, 1);
v___x_2512_ = lean_box(0);
lean_inc_ref(v_e_2464_);
v___x_2513_ = l_Lean_Expr_mdata___override(v___x_2512_, v_e_2464_);
v___x_2514_ = lean_box(0);
v___x_2515_ = lean_box(0);
v___x_2516_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ref_2511_, v___x_2513_, v___x_2514_, v___x_2514_, v___x_2515_, v___x_2516_, v___x_2516_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2517_ = _res.v0;
v___y_2518_ = _res.v1;
}
if (v___y_2518_ == 0)
{
lean_dec(v___y_2517_);
if (lean_ptr_tag(v_e_2464_) == 1)
{
lean_object* v_fvarId_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; 
v_fvarId_2519_ = lean_ctor_get(v_e_2464_, 0);
lean_inc(v_fvarId_2519_);
lean_dec_ref_known(v_e_2464_, 1);
v___x_2520_ = lean_array_push(v_clears_2469_, v_fvarId_2519_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2521_ = lean_apply_11(v_cont_2468_, v_g_2466_, v_fs_2467_, v___x_2520_, v_a_2470_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2521_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2521_);
lean_dec_ref(v___x_2521_);
return _res;
}
else
{
lean_object* v___x_2522_; 
lean_dec_ref(v_e_2464_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2522_ = lean_apply_11(v_cont_2468_, v_g_2466_, v_fs_2467_, v_clears_2469_, v_a_2470_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2522_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2522_);
lean_dec_ref(v___x_2522_);
return _res;
}
}
else
{
uint8_t v_tag_2523_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2517_, v_tag_2523_};
return _res;
}
}
case 4:
{
lean_object* v_ref_2524_; lean_object* v_a_2525_; lean_object* v_a_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; uint8_t v___x_2531_; lean_object* v___y_2532_; uint8_t v___y_2533_; 
lean_dec_ref(v___f_2472_);
lean_dec_ref(v___f_2471_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v___f_2463_);
v_ref_2524_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2524_);
v_a_2525_ = lean_ctor_get(v_pat_2462_, 1);
lean_inc_ref(v_a_2525_);
v_a_2526_ = lean_ctor_get(v_pat_2462_, 2);
lean_inc(v_a_2526_);
lean_dec_ref_known(v_pat_2462_, 3);
v___x_2527_ = lean_box(0);
lean_inc_ref(v_e_2464_);
v___x_2528_ = l_Lean_Expr_mdata___override(v___x_2527_, v_e_2464_);
v___x_2529_ = lean_box(0);
v___x_2530_ = lean_box(0);
v___x_2531_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ref_2524_, v___x_2528_, v___x_2529_, v___x_2529_, v___x_2530_, v___x_2531_, v___x_2531_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2532_ = _res.v0;
v___y_2533_ = _res.v1;
}
if (v___y_2533_ == 0)
{
lean_object* v___y_2534_; uint8_t v___y_2535_; 
lean_dec(v___y_2532_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v_a_2526_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
if (v___y_2535_ == 0)
{
lean_object* v___y_2537_; lean_object* v___y_2538_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___x_2551_; 
lean_inc_ref(v_e_2464_);
v___x_2551_ = lean_infer_type(v_e_2464_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
if (lean_ptr_tag(v___x_2551_) == 0)
{
lean_object* v_a_2552_; lean_object* v___y_2553_; uint8_t v___y_2554_; 
v_a_2552_ = lean_ctor_get(v___x_2551_, 0);
lean_inc_n(v_a_2552_, 2);
lean_dec_ref_known(v___x_2551_, 1);
lean_inc(v___y_2534_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2552_, v___y_2534_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2553_ = _res.v0;
v___y_2554_ = _res.v1;
}
if (v___y_2554_ == 0)
{
uint8_t v___x_2555_; 
v___x_2555_ = lean_unbox(v___y_2553_);
lean_dec(v___y_2553_);
if (v___x_2555_ == 0)
{
lean_object* v___x_2556_; lean_object* v___y_2557_; uint8_t v___y_2558_; 
v___x_2556_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___closed__3));
lean_inc_ref(v_e_2464_);
lean_inc(v___y_2534_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_throwTypeMismatchError___redArg(v___x_2556_, v___y_2534_, v_a_2552_, v_e_2464_, v___x_2529_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2557_ = _res.v0;
v___y_2558_ = _res.v1;
}
if (v___y_2558_ == 0)
{
lean_dec(v___y_2557_);
v___y_2537_ = v___y_2473_;
v___y_2538_ = v___y_2474_;
v___y_2539_ = v___y_2475_;
v___y_2540_ = v___y_2476_;
v___y_2541_ = v___y_2477_;
v___y_2542_ = v___y_2478_;
goto v___jp_2536_;
}
else
{
uint8_t v_tag_2559_; 
lean_dec(v___y_2534_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_tag_2559_ = 1;
struct lean_results_1 _res = {v___y_2557_, v_tag_2559_};
return _res;
}
}
else
{
lean_dec(v_a_2552_);
v___y_2537_ = v___y_2473_;
v___y_2538_ = v___y_2474_;
v___y_2539_ = v___y_2475_;
v___y_2540_ = v___y_2476_;
v___y_2541_ = v___y_2477_;
v___y_2542_ = v___y_2478_;
goto v___jp_2536_;
}
}
else
{
uint8_t v_tag_2560_; 
lean_dec(v_a_2552_);
lean_dec(v___y_2534_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_tag_2560_ = 1;
struct lean_results_1 _res = {v___y_2553_, v_tag_2560_};
return _res;
}
}
else
{
lean_object* v_a_2561_; uint8_t v_tag_2562_; 
lean_dec(v___y_2534_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_a_2561_ = lean_ctor_get(v___x_2551_, 0);
lean_inc(v_a_2561_);
lean_dec_ref_known(v___x_2551_, 1);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v_a_2561_, v_tag_2562_};
return _res;
}
v___jp_2536_:
{
if (lean_ptr_tag(v_e_2464_) == 1)
{
lean_object* v_fvarId_2543_; lean_object* v___y_2544_; uint8_t v___y_2545_; 
v_fvarId_2543_ = lean_ctor_get(v_e_2464_, 0);
lean_inc(v_fvarId_2543_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDeclDefEq(v_g_2466_, v_fvarId_2543_, v___y_2534_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_);
v___y_2544_ = _res.v0;
v___y_2545_ = _res.v1;
}
if (v___y_2545_ == 0)
{
lean_object* v___y_2546_; uint8_t v___y_2547_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v___y_2544_, v_fs_2467_, v_clears_2469_, v_e_2464_, v_a_2470_, v_a_2525_, v_cont_2468_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_);
v___y_2546_ = _res.v0;
v___y_2547_ = _res.v1;
}
lean_dec_ref_known(v_e_2464_, 1);
struct lean_results_1 _res = {v___y_2546_, v___y_2547_};
return _res;
}
else
{
uint8_t v_tag_2548_; 
lean_dec_ref_known(v_e_2464_, 1);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
v_tag_2548_ = 1;
struct lean_results_1 _res = {v___y_2544_, v_tag_2548_};
return _res;
}
}
else
{
lean_object* v___y_2549_; uint8_t v___y_2550_; 
lean_dec(v___y_2534_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_g_2466_, v_fs_2467_, v_clears_2469_, v_e_2464_, v_a_2470_, v_a_2525_, v_cont_2468_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
lean_dec_ref(v_e_2464_);
struct lean_results_1 _res = {v___y_2549_, v___y_2550_};
return _res;
}
}
}
else
{
uint8_t v_tag_2563_; 
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_tag_2563_ = 1;
struct lean_results_1 _res = {v___y_2534_, v_tag_2563_};
return _res;
}
}
else
{
uint8_t v_tag_2564_; 
lean_dec(v_a_2526_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_e_2464_);
v_tag_2564_ = 1;
struct lean_results_1 _res = {v___y_2532_, v_tag_2564_};
return _res;
}
}
case 0:
{
lean_object* v_ref_2565_; lean_object* v_a_2566_; lean_object* v___x_2567_; 
lean_dec_ref(v___f_2472_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
lean_dec_ref(v___f_2463_);
v_ref_2565_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2565_);
v_a_2566_ = lean_ctor_get(v_pat_2462_, 1);
lean_inc_ref(v_a_2566_);
lean_dec_ref_known(v_pat_2462_, 2);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2567_ = lean_apply_9(v___f_2471_, v_ref_2565_, v_a_2566_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2567_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2567_);
lean_dec_ref(v___x_2567_);
return _res;
}
case 6:
{
lean_object* v_a_2568_; 
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
lean_dec_ref(v___f_2463_);
v_a_2568_ = lean_ctor_get(v_pat_2462_, 1);
if (lean_obj_tag(v_a_2568_) == 1)
{
lean_object* v_tail_2569_; 
v_tail_2569_ = lean_ctor_get(v_a_2568_, 1);
if (lean_obj_tag(v_tail_2569_) == 0)
{
lean_object* v_ref_2570_; lean_object* v_head_2571_; lean_object* v___x_2572_; 
lean_inc_ref(v_a_2568_);
lean_dec_ref(v___f_2472_);
v_ref_2570_ = lean_ctor_get(v_pat_2462_, 0);
lean_inc(v_ref_2570_);
lean_dec_ref_known(v_pat_2462_, 2);
v_head_2571_ = lean_ctor_get(v_a_2568_, 0);
lean_inc(v_head_2571_);
lean_dec_ref_known(v_a_2568_, 2);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2572_ = lean_apply_9(v___f_2471_, v_ref_2570_, v_head_2571_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2572_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2572_);
lean_dec_ref(v___x_2572_);
return _res;
}
else
{
lean_object* v___x_2573_; 
lean_dec_ref(v___f_2471_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2573_ = lean_apply_8(v___f_2472_, v_pat_2462_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2573_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2573_);
lean_dec_ref(v___x_2573_);
return _res;
}
}
else
{
lean_object* v___x_2574_; 
lean_dec_ref(v___f_2471_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2574_ = lean_apply_8(v___f_2472_, v_pat_2462_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2574_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2574_);
lean_dec_ref(v___x_2574_);
return _res;
}
}
default: 
{
lean_object* v___x_2575_; 
lean_dec_ref(v___f_2471_);
lean_dec(v_a_2470_);
lean_dec_ref(v_clears_2469_);
lean_dec_ref(v_cont_2468_);
lean_dec(v_fs_2467_);
lean_dec(v_g_2466_);
lean_dec_ref(v_asFVar_2465_);
lean_dec_ref(v_e_2464_);
lean_dec_ref(v___f_2463_);
lean_inc(v___y_2478_);
lean_inc_ref(v___y_2477_);
lean_inc(v___y_2476_);
lean_inc_ref(v___y_2475_);
lean_inc(v___y_2474_);
lean_inc_ref(v___y_2473_);
v___x_2575_ = lean_apply_8(v___f_2472_, v_pat_2462_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2575_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2575_);
lean_dec_ref(v___x_2575_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_pat_2576_ = _args[0];
lean_object* v___f_2577_ = _args[1];
lean_object* v_e_2578_ = _args[2];
lean_object* v_asFVar_2579_ = _args[3];
lean_object* v_g_2580_ = _args[4];
lean_object* v_fs_2581_ = _args[5];
lean_object* v_cont_2582_ = _args[6];
lean_object* v_clears_2583_ = _args[7];
lean_object* v_a_2584_ = _args[8];
lean_object* v___f_2585_ = _args[9];
lean_object* v___f_2586_ = _args[10];
lean_object* v___y_2587_ = _args[11];
lean_object* v___y_2588_ = _args[12];
lean_object* v___y_2589_ = _args[13];
lean_object* v___y_2590_ = _args[14];
lean_object* v___y_2591_ = _args[15];
lean_object* v___y_2592_ = _args[16];
lean_object* v___y_2593_ = _args[17];
_start:
{
lean_object* v_res_2594_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7(v_pat_2576_, v___f_2577_, v_e_2578_, v_asFVar_2579_, v_g_2580_, v_fs_2581_, v_cont_2582_, v_clears_2583_, v_a_2584_, v___f_2585_, v___f_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
v_res_2594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2594_, 0, _res.v0);
}
lean_dec(v___y_2592_);
lean_dec_ref(v___y_2591_);
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
return v_res_2594_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(lean_object* v_g_2595_, lean_object* v_fs_2596_, lean_object* v_clears_2597_, lean_object* v_e_2598_, lean_object* v_a_2599_, lean_object* v_pat_2600_, lean_object* v_cont_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_asFVar_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v_e_2612_; lean_object* v___f_2613_; lean_object* v___f_2614_; lean_object* v___y_2616_; lean_object* v_ref_2630_; 
v_asFVar_2609_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___closed__0));
v___x_2610_ = lean_box(1);
v___x_2611_ = l_Lean_instInhabitedExpr;
lean_inc_n(v_fs_2596_, 3);
v_e_2612_ = l_Lean_Meta_FVarSubst_apply(v_fs_2596_, v_e_2598_);
lean_inc_n(v_a_2599_, 2);
lean_inc_ref_n(v_clears_2597_, 2);
lean_inc_n(v_g_2595_, 2);
lean_inc_ref_n(v_cont_2601_, 2);
lean_inc_ref_n(v_e_2612_, 2);
v___f_2613_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__1___boxed), 15, 6);
lean_closure_set(v___f_2613_, 0, v_e_2612_);
lean_closure_set(v___f_2613_, 1, v_cont_2601_);
lean_closure_set(v___f_2613_, 2, v_g_2595_);
lean_closure_set(v___f_2613_, 3, v_fs_2596_);
lean_closure_set(v___f_2613_, 4, v_clears_2597_);
lean_closure_set(v___f_2613_, 5, v_a_2599_);
v___f_2614_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__2___boxed), 15, 6);
lean_closure_set(v___f_2614_, 0, v_e_2612_);
lean_closure_set(v___f_2614_, 1, v_g_2595_);
lean_closure_set(v___f_2614_, 2, v_fs_2596_);
lean_closure_set(v___f_2614_, 3, v_clears_2597_);
lean_closure_set(v___f_2614_, 4, v_a_2599_);
lean_closure_set(v___f_2614_, 5, v_cont_2601_);
v_ref_2630_ = lean_ctor_get(v_pat_2600_, 0);
lean_inc(v_ref_2630_);
v___y_2616_ = v_ref_2630_;
goto v___jp_2615_;
v___jp_2615_:
{
lean_object* v_toCold_2617_; lean_object* v_currRecDepth_2618_; lean_object* v_ref_2619_; uint16_t v_optionFlags_2620_; uint8_t v_suppressElabErrors_2621_; uint8_t v_checkDeprecated_2622_; uint8_t v_isRecordingDeps_2623_; lean_object* v___f_2624_; lean_object* v___y_2625_; lean_object* v_ref_2626_; lean_object* v___x_2627_; lean_object* v___y_2628_; uint8_t v___y_2629_; 
v_toCold_2617_ = lean_ctor_get(v_a_2606_, 0);
v_currRecDepth_2618_ = lean_ctor_get(v_a_2606_, 1);
v_ref_2619_ = lean_ctor_get(v_a_2606_, 2);
v_optionFlags_2620_ = lean_ctor_get_uint16(v_a_2606_, sizeof(void*)*3);
v_suppressElabErrors_2621_ = lean_ctor_get_uint8(v_a_2606_, sizeof(void*)*3 + 2);
v_checkDeprecated_2622_ = lean_ctor_get_uint8(v_a_2606_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2623_ = lean_ctor_get_uint8(v_a_2606_, sizeof(void*)*3 + 4);
lean_inc(v___y_2616_);
lean_inc_ref(v_pat_2600_);
lean_inc_n(v_g_2595_, 2);
lean_inc_ref(v_e_2612_);
lean_inc_ref(v_cont_2601_);
lean_inc_ref(v_clears_2597_);
lean_inc(v_fs_2596_);
lean_inc(v_a_2599_);
v___f_2624_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__6___boxed), 19, 11);
lean_closure_set(v___f_2624_, 0, v_a_2599_);
lean_closure_set(v___f_2624_, 1, v_fs_2596_);
lean_closure_set(v___f_2624_, 2, v_clears_2597_);
lean_closure_set(v___f_2624_, 3, v_cont_2601_);
lean_closure_set(v___f_2624_, 4, v_e_2612_);
lean_closure_set(v___f_2624_, 5, v___x_2610_);
lean_closure_set(v___f_2624_, 6, v_g_2595_);
lean_closure_set(v___f_2624_, 7, v___x_2611_);
lean_closure_set(v___f_2624_, 8, v_pat_2600_);
lean_closure_set(v___f_2624_, 9, v___y_2616_);
lean_closure_set(v___f_2624_, 10, v_asFVar_2609_);
v___y_2625_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__7___boxed), 18, 11);
lean_closure_set(v___y_2625_, 0, v_pat_2600_);
lean_closure_set(v___y_2625_, 1, v___f_2613_);
lean_closure_set(v___y_2625_, 2, v_e_2612_);
lean_closure_set(v___y_2625_, 3, v_asFVar_2609_);
lean_closure_set(v___y_2625_, 4, v_g_2595_);
lean_closure_set(v___y_2625_, 5, v_fs_2596_);
lean_closure_set(v___y_2625_, 6, v_cont_2601_);
lean_closure_set(v___y_2625_, 7, v_clears_2597_);
lean_closure_set(v___y_2625_, 8, v_a_2599_);
lean_closure_set(v___y_2625_, 9, v___f_2614_);
lean_closure_set(v___y_2625_, 10, v___f_2624_);
v_ref_2626_ = l_Lean_replaceRef(v___y_2616_, v_ref_2619_);
lean_dec(v___y_2616_);
lean_inc(v_currRecDepth_2618_);
lean_inc_ref(v_toCold_2617_);
v___x_2627_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2627_, 0, v_toCold_2617_);
lean_ctor_set(v___x_2627_, 1, v_currRecDepth_2618_);
lean_ctor_set(v___x_2627_, 2, v_ref_2626_);
lean_ctor_set_uint16(v___x_2627_, sizeof(void*)*3, v_optionFlags_2620_);
lean_ctor_set_uint8(v___x_2627_, sizeof(void*)*3 + 2, v_suppressElabErrors_2621_);
lean_ctor_set_uint8(v___x_2627_, sizeof(void*)*3 + 3, v_checkDeprecated_2622_);
lean_ctor_set_uint8(v___x_2627_, sizeof(void*)*3 + 4, v_isRecordingDeps_2623_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v_g_2595_, v___y_2625_, v_a_2602_, v_a_2603_, v_a_2604_, v_a_2605_, v___x_2627_, v_a_2607_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
lean_dec_ref_known(v___x_2627_, 3);
struct lean_results_1 _res = {v___y_2628_, v___y_2629_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(lean_object* v_g_2631_, lean_object* v_fs_2632_, lean_object* v_clears_2633_, lean_object* v_a_2634_, lean_object* v_pats_2635_, lean_object* v_cont_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_){
_start:
{
if (!lean_is_scalar(v_pats_2635_))
{
lean_object* v_head_2645_; lean_object* v_tail_2646_; lean_object* v_fst_2647_; lean_object* v_snd_2648_; lean_object* v___f_2649_; lean_object* v___y_2650_; uint8_t v___y_2651_; 
v_head_2645_ = lean_ctor_get(v_pats_2635_, 0);
lean_inc(v_head_2645_);
v_tail_2646_ = lean_ctor_get(v_pats_2635_, 1);
lean_inc(v_tail_2646_);
lean_dec_ref_known(v_pats_2635_, 2);
v_fst_2647_ = lean_ctor_get(v_head_2645_, 0);
lean_inc(v_fst_2647_);
v_snd_2648_ = lean_ctor_get(v_head_2645_, 1);
lean_inc(v_snd_2648_);
lean_dec(v_head_2645_);
v___f_2649_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0___boxed), 13, 2);
lean_closure_set(v___f_2649_, 0, v_tail_2646_);
lean_closure_set(v___f_2649_, 1, v_cont_2636_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_g_2631_, v_fs_2632_, v_clears_2633_, v_snd_2648_, v_a_2634_, v_fst_2647_, v___f_2649_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
v___y_2650_ = _res.v0;
v___y_2651_ = _res.v1;
}
lean_dec(v_snd_2648_);
struct lean_results_1 _res = {v___y_2650_, v___y_2651_};
return _res;
}
else
{
lean_object* v___x_2644_; 
lean_inc(v_a_2642_);
lean_inc_ref(v_a_2641_);
lean_inc(v_a_2640_);
lean_inc_ref(v_a_2639_);
lean_inc(v_a_2638_);
lean_inc_ref(v_a_2637_);
v___x_2644_ = lean_apply_11(v_cont_2636_, v_g_2631_, v_fs_2632_, v_clears_2633_, v_a_2634_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2644_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2644_);
lean_dec_ref(v___x_2644_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___lam__0(lean_object* v_tail_2652_, lean_object* v_cont_2653_, lean_object* v_g_2654_, lean_object* v_fs_2655_, lean_object* v_clears_2656_, lean_object* v_a_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(v_g_2654_, v_fs_2655_, v_clears_2656_, v_a_2657_, v_tail_2652_, v_cont_2653_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg___boxed(lean_object* v_g_2667_, lean_object* v_fs_2668_, lean_object* v_clears_2669_, lean_object* v_a_2670_, lean_object* v_pats_2671_, lean_object* v_cont_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_){
_start:
{
lean_object* v_res_2680_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(v_g_2667_, v_fs_2668_, v_clears_2669_, v_a_2670_, v_pats_2671_, v_cont_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_);
v_res_2680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2680_, 0, _res.v0);
}
lean_dec(v_a_2678_);
lean_dec_ref(v_a_2677_);
lean_dec(v_a_2676_);
lean_dec_ref(v_a_2675_);
lean_dec(v_a_2674_);
lean_dec_ref(v_a_2673_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg___boxed(lean_object* v_fs_2681_, lean_object* v_clears_2682_, lean_object* v_cont_2683_, lean_object* v_as_2684_, lean_object* v_i_2685_, lean_object* v_stop_2686_, lean_object* v_b_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_){
_start:
{
size_t v_i_boxed_2695_; size_t v_stop_boxed_2696_; lean_object* v_res_2697_; 
v_i_boxed_2695_ = lean_unbox_usize(v_i_2685_);
lean_dec(v_i_2685_);
v_stop_boxed_2696_ = lean_unbox_usize(v_stop_2686_);
lean_dec(v_stop_2686_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg(v_fs_2681_, v_clears_2682_, v_cont_2683_, v_as_2684_, v_i_boxed_2695_, v_stop_boxed_2696_, v_b_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_);
v_res_2697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2697_, 0, _res.v0);
}
lean_dec(v___y_2693_);
lean_dec_ref(v___y_2692_);
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2690_);
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
lean_dec_ref(v_as_2684_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___boxed(lean_object* v_g_2698_, lean_object* v_fs_2699_, lean_object* v_clears_2700_, lean_object* v_e_2701_, lean_object* v_a_2702_, lean_object* v_pat_2703_, lean_object* v_cont_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v_res_2712_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_g_2698_, v_fs_2699_, v_clears_2700_, v_e_2701_, v_a_2702_, v_pat_2703_, v_cont_2704_, v_a_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_);
v_res_2712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2712_, 0, _res.v0);
}
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
lean_dec(v_a_2708_);
lean_dec_ref(v_a_2707_);
lean_dec(v_a_2706_);
lean_dec_ref(v_a_2705_);
lean_dec_ref(v_e_2701_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg___boxed(lean_object* v_fs_2713_, lean_object* v_clears_2714_, lean_object* v_cont_2715_, lean_object* v_a_2716_, lean_object* v_goal_2717_, lean_object* v_ctorName_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg(v_fs_2713_, v_clears_2714_, v_cont_2715_, v_a_2716_, v_goal_2717_, v_ctorName_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_, v_a_2723_, v_a_2724_, v_a_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec(v_a_2725_);
lean_dec_ref(v_a_2724_);
lean_dec(v_a_2723_);
lean_dec_ref(v_a_2722_);
lean_dec(v_a_2721_);
lean_dec_ref(v_a_2720_);
lean_dec(v_ctorName_2718_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue(lean_object* v_00_u03b1_2728_, lean_object* v_g_2729_, lean_object* v_fs_2730_, lean_object* v_clears_2731_, lean_object* v_a_2732_, lean_object* v_pats_2733_, lean_object* v_cont_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(v_g_2729_, v_fs_2730_, v_clears_2731_, v_a_2732_, v_pats_2733_, v_cont_2734_, v_a_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___boxed(lean_object* v_00_u03b1_2744_, lean_object* v_g_2745_, lean_object* v_fs_2746_, lean_object* v_clears_2747_, lean_object* v_a_2748_, lean_object* v_pats_2749_, lean_object* v_cont_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_){
_start:
{
lean_object* v_res_2758_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue(v_00_u03b1_2744_, v_g_2745_, v_fs_2746_, v_clears_2747_, v_a_2748_, v_pats_2749_, v_cont_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_);
v_res_2758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2758_, 0, _res.v0);
}
lean_dec(v_a_2756_);
lean_dec_ref(v_a_2755_);
lean_dec(v_a_2754_);
lean_dec_ref(v_a_2753_);
lean_dec(v_a_2752_);
lean_dec_ref(v_a_2751_);
return v_res_2758_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align(lean_object* v_00_u03b1_2759_, lean_object* v_fs_2760_, lean_object* v_clears_2761_, lean_object* v_cont_2762_, lean_object* v_a_2763_, lean_object* v_goal_2764_, lean_object* v_ctorName_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___redArg(v_fs_2760_, v_clears_2761_, v_cont_2762_, v_a_2763_, v_goal_2764_, v_ctorName_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align___boxed(lean_object* v_00_u03b1_2776_, lean_object* v_fs_2777_, lean_object* v_clears_2778_, lean_object* v_cont_2779_, lean_object* v_a_2780_, lean_object* v_goal_2781_, lean_object* v_ctorName_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_){
_start:
{
lean_object* v_res_2791_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_align(v_00_u03b1_2776_, v_fs_2777_, v_clears_2778_, v_cont_2779_, v_a_2780_, v_goal_2781_, v_ctorName_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_, v_a_2789_);
v_res_2791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2791_, 0, _res.v0);
}
lean_dec(v_a_2789_);
lean_dec_ref(v_a_2788_);
lean_dec(v_a_2787_);
lean_dec_ref(v_a_2786_);
lean_dec(v_a_2785_);
lean_dec_ref(v_a_2784_);
lean_dec(v_ctorName_2782_);
return v_res_2791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7(lean_object* v_00_u03b1_2792_, lean_object* v_mvarId_2793_, lean_object* v_x_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v_mvarId_2793_, v_x_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___boxed(lean_object* v_00_u03b1_2804_, lean_object* v_mvarId_2805_, lean_object* v_x_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_){
_start:
{
lean_object* v_res_2814_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7(v_00_u03b1_2804_, v_mvarId_2805_, v_x_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v_res_2814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2814_, 0, _res.v0);
}
lean_dec(v___y_2812_);
lean_dec_ref(v___y_2811_);
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2809_);
lean_dec(v___y_2808_);
lean_dec_ref(v___y_2807_);
return v_res_2814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore(lean_object* v_00_u03b1_2815_, lean_object* v_g_2816_, lean_object* v_fs_2817_, lean_object* v_clears_2818_, lean_object* v_e_2819_, lean_object* v_a_2820_, lean_object* v_pat_2821_, lean_object* v_cont_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_g_2816_, v_fs_2817_, v_clears_2818_, v_e_2819_, v_a_2820_, v_pat_2821_, v_cont_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___boxed(lean_object* v_00_u03b1_2832_, lean_object* v_g_2833_, lean_object* v_fs_2834_, lean_object* v_clears_2835_, lean_object* v_e_2836_, lean_object* v_a_2837_, lean_object* v_pat_2838_, lean_object* v_cont_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_){
_start:
{
lean_object* v_res_2847_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore(v_00_u03b1_2832_, v_g_2833_, v_fs_2834_, v_clears_2835_, v_e_2836_, v_a_2837_, v_pat_2838_, v_cont_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_);
v_res_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2847_, 0, _res.v0);
}
lean_dec(v_a_2845_);
lean_dec_ref(v_a_2844_);
lean_dec(v_a_2843_);
lean_dec_ref(v_a_2842_);
lean_dec(v_a_2841_);
lean_dec_ref(v_a_2840_);
lean_dec_ref(v_e_2836_);
return v_res_2847_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3(lean_object* v_00_u03b1_2848_, lean_object* v_fs_2849_, lean_object* v_clears_2850_, lean_object* v_cont_2851_, lean_object* v_as_2852_, size_t v_i_2853_, size_t v_stop_2854_, lean_object* v_b_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___redArg(v_fs_2849_, v_clears_2850_, v_cont_2851_, v_as_2852_, v_i_2853_, v_stop_2854_, v_b_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3___boxed(lean_object* v_00_u03b1_2865_, lean_object* v_fs_2866_, lean_object* v_clears_2867_, lean_object* v_cont_2868_, lean_object* v_as_2869_, lean_object* v_i_2870_, lean_object* v_stop_2871_, lean_object* v_b_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
size_t v_i_boxed_2880_; size_t v_stop_boxed_2881_; lean_object* v_res_2882_; 
v_i_boxed_2880_ = lean_unbox_usize(v_i_2870_);
lean_dec(v_i_2870_);
v_stop_boxed_2881_ = lean_unbox_usize(v_stop_2871_);
lean_dec(v_stop_2871_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__3(v_00_u03b1_2865_, v_fs_2866_, v_clears_2867_, v_cont_2868_, v_as_2869_, v_i_boxed_2880_, v_stop_boxed_2881_, v_b_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_);
v_res_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2882_, 0, _res.v0);
}
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec_ref(v_as_2869_);
return v_res_2882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5(lean_object* v_mvarId_2883_, lean_object* v_val_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___redArg(v_mvarId_2883_, v_val_2884_, v___y_2888_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5___boxed(lean_object* v_mvarId_2894_, lean_object* v_val_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
lean_object* v_res_2903_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5(v_mvarId_2894_, v_val_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_);
v_res_2903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2903_, 0, _res.v0);
}
lean_dec(v___y_2901_);
lean_dec_ref(v___y_2900_);
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
return v_res_2903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8(lean_object* v_00_u03b1_2904_, lean_object* v_msg_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___redArg(v_msg_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8___boxed(lean_object* v_00_u03b1_2915_, lean_object* v_msg_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_){
_start:
{
lean_object* v_res_2924_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8(v_00_u03b1_2915_, v_msg_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_);
v_res_2924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2924_, 0, _res.v0);
}
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
lean_dec(v___y_2920_);
lean_dec_ref(v___y_2919_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5(lean_object* v_00_u03b2_2925_, lean_object* v_x_2926_, lean_object* v_x_2927_, lean_object* v_x_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5___redArg(v_x_2926_, v_x_2927_, v_x_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9(lean_object* v_msgData_2930_, lean_object* v_macroStack_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___redArg(v_msgData_2930_, v_macroStack_2931_, v___y_2936_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9___boxed(lean_object* v_msgData_2941_, lean_object* v_macroStack_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_){
_start:
{
lean_object* v_res_2950_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__8_spec__9(v_msgData_2941_, v_macroStack_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_);
v_res_2950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2950_, 0, _res.v0);
}
lean_dec(v___y_2948_);
lean_dec_ref(v___y_2947_);
lean_dec(v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
return v_res_2950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7(lean_object* v_00_u03b2_2951_, lean_object* v_x_2952_, size_t v_x_2953_, size_t v_x_2954_, lean_object* v_x_2955_, lean_object* v_x_2956_){
_start:
{
lean_object* v___x_2957_; 
v___x_2957_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___redArg(v_x_2952_, v_x_2953_, v_x_2954_, v_x_2955_, v_x_2956_);
return v___x_2957_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7___boxed(lean_object* v_00_u03b2_2958_, lean_object* v_x_2959_, lean_object* v_x_2960_, lean_object* v_x_2961_, lean_object* v_x_2962_, lean_object* v_x_2963_){
_start:
{
size_t v_x_18516__boxed_2964_; size_t v_x_18517__boxed_2965_; lean_object* v_res_2966_; 
v_x_18516__boxed_2964_ = lean_unbox_usize(v_x_2960_);
lean_dec(v_x_2960_);
v_x_18517__boxed_2965_ = lean_unbox_usize(v_x_2961_);
lean_dec(v_x_2961_);
v_res_2966_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7(v_00_u03b2_2958_, v_x_2959_, v_x_18516__boxed_2964_, v_x_18517__boxed_2965_, v_x_2962_, v_x_2963_);
return v_res_2966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10(lean_object* v_00_u03b2_2967_, lean_object* v_n_2968_, lean_object* v_k_2969_, lean_object* v_v_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10___redArg(v_n_2968_, v_k_2969_, v_v_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11(lean_object* v_00_u03b2_2972_, size_t v_depth_2973_, lean_object* v_keys_2974_, lean_object* v_vals_2975_, lean_object* v_heq_2976_, lean_object* v_i_2977_, lean_object* v_entries_2978_){
_start:
{
lean_object* v___x_2979_; 
v___x_2979_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___redArg(v_depth_2973_, v_keys_2974_, v_vals_2975_, v_i_2977_, v_entries_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11___boxed(lean_object* v_00_u03b2_2980_, lean_object* v_depth_2981_, lean_object* v_keys_2982_, lean_object* v_vals_2983_, lean_object* v_heq_2984_, lean_object* v_i_2985_, lean_object* v_entries_2986_){
_start:
{
size_t v_depth_boxed_2987_; lean_object* v_res_2988_; 
v_depth_boxed_2987_ = lean_unbox_usize(v_depth_2981_);
lean_dec(v_depth_2981_);
v_res_2988_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__11(v_00_u03b2_2980_, v_depth_boxed_2987_, v_keys_2982_, v_vals_2983_, v_heq_2984_, v_i_2985_, v_entries_2986_);
lean_dec_ref(v_vals_2983_);
lean_dec_ref(v_keys_2982_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13(lean_object* v_00_u03b2_2989_, lean_object* v_x_2990_, lean_object* v_x_2991_, lean_object* v_x_2992_, lean_object* v_x_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__5_spec__5_spec__7_spec__10_spec__13___redArg(v_x_2990_, v_x_2991_, v_x_2992_, v_x_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0(lean_object* v_a_2995_, lean_object* v_as_2996_, size_t v_i_2997_, size_t v_stop_2998_){
_start:
{
uint8_t v___x_2999_; 
v___x_2999_ = lean_usize_dec_eq(v_i_2997_, v_stop_2998_);
if (v___x_2999_ == 0)
{
lean_object* v___x_3000_; uint8_t v___x_3001_; 
v___x_3000_ = lean_array_uget_borrowed(v_as_2996_, v_i_2997_);
v___x_3001_ = l_Lean_instBEqFVarId_beq(v_a_2995_, v___x_3000_);
if (v___x_3001_ == 0)
{
size_t v___x_3002_; size_t v___x_3003_; 
v___x_3002_ = ((size_t)1ULL);
v___x_3003_ = lean_usize_add(v_i_2997_, v___x_3002_);
v_i_2997_ = v___x_3003_;
goto _start;
}
else
{
return v___x_3001_;
}
}
else
{
uint8_t v___x_3005_; 
v___x_3005_ = 0;
return v___x_3005_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0___boxed(lean_object* v_a_3006_, lean_object* v_as_3007_, lean_object* v_i_3008_, lean_object* v_stop_3009_){
_start:
{
size_t v_i_boxed_3010_; size_t v_stop_boxed_3011_; uint8_t v_res_3012_; lean_object* v_r_3013_; 
v_i_boxed_3010_ = lean_unbox_usize(v_i_3008_);
lean_dec(v_i_3008_);
v_stop_boxed_3011_ = lean_unbox_usize(v_stop_3009_);
lean_dec(v_stop_3009_);
v_res_3012_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0(v_a_3006_, v_as_3007_, v_i_boxed_3010_, v_stop_boxed_3011_);
lean_dec_ref(v_as_3007_);
lean_dec(v_a_3006_);
v_r_3013_ = lean_box(v_res_3012_);
return v_r_3013_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0(lean_object* v_as_3014_, lean_object* v_a_3015_){
_start:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; uint8_t v___x_3018_; 
v___x_3016_ = lean_unsigned_to_nat(0u);
v___x_3017_ = lean_array_get_size(v_as_3014_);
v___x_3018_ = lean_nat_dec_lt(v___x_3016_, v___x_3017_);
if (v___x_3018_ == 0)
{
return v___x_3018_;
}
else
{
size_t v___x_3019_; size_t v___x_3020_; uint8_t v___x_3021_; 
v___x_3019_ = ((size_t)0ULL);
v___x_3020_ = lean_usize_of_nat(v___x_3017_);
v___x_3021_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0_spec__0(v_a_3015_, v_as_3014_, v___x_3019_, v___x_3020_);
return v___x_3021_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0___boxed(lean_object* v_as_3022_, lean_object* v_a_3023_){
_start:
{
uint8_t v_res_3024_; lean_object* v_r_3025_; 
v_res_3024_ = l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0(v_as_3022_, v_a_3023_);
lean_dec(v_a_3023_);
lean_dec_ref(v_as_3022_);
v_r_3025_ = lean_box(v_res_3024_);
return v_r_3025_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1(lean_object* v_snd_3026_, lean_object* v___y_3027_){
_start:
{
uint8_t v___x_3028_; 
v___x_3028_ = l_Array_contains___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__0(v_snd_3026_, v___y_3027_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed(lean_object* v_snd_3029_, lean_object* v___y_3030_){
_start:
{
uint8_t v_res_3031_; lean_object* v_r_3032_; 
v_res_3031_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1(v_snd_3029_, v___y_3030_);
lean_dec(v___y_3030_);
lean_dec(v_snd_3029_);
v_r_3032_ = lean_box(v_res_3031_);
return v_r_3032_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0(lean_object* v_x_3033_){
_start:
{
uint8_t v___x_3034_; 
v___x_3034_ = 0;
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0___boxed(lean_object* v_x_3035_){
_start:
{
uint8_t v_res_3036_; lean_object* v_r_3037_; 
v_res_3036_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__0(v_x_3035_);
lean_dec(v_x_3035_);
v_r_3037_ = lean_box(v_res_3036_);
return v_r_3037_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3039_ = lean_box(0);
v___x_3040_ = lean_unsigned_to_nat(16u);
v___x_3041_ = lean_mk_array(v___x_3040_, v___x_3039_);
return v___x_3041_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3042_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__1);
v___x_3043_ = lean_unsigned_to_nat(0u);
v___x_3044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3043_);
lean_ctor_set(v___x_3044_, 1, v___x_3042_);
return v___x_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_as_3045_, size_t v_sz_3046_, size_t v_i_3047_, lean_object* v_b_3048_, lean_object* v___y_3049_){
_start:
{
uint8_t v___x_3051_; 
v___x_3051_ = lean_usize_dec_lt(v_i_3047_, v_sz_3046_);
if (v___x_3051_ == 0)
{
uint8_t v_tag_3052_; 
v_tag_3052_ = 0;
struct lean_results_1 _res = {v_b_3048_, v_tag_3052_};
return _res;
}
else
{
lean_object* v_snd_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3186_; 
v_snd_3053_ = lean_ctor_get(v_b_3048_, 1);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_b_3048_);
if (v_isSharedCheck_3186_ == 0)
{
lean_object* v_unused_3187_; 
v_unused_3187_ = lean_ctor_get(v_b_3048_, 0);
lean_dec(v_unused_3187_);
v___x_3055_ = v_b_3048_;
v_isShared_3056_ = v_isSharedCheck_3186_;
goto v_resetjp_3054_;
}
else
{
lean_inc(v_snd_3053_);
lean_dec(v_b_3048_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3186_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
lean_object* v___x_3057_; lean_object* v_a_3059_; lean_object* v_a_3067_; 
v___x_3057_ = lean_box(0);
v_a_3067_ = lean_array_uget_borrowed(v_as_3045_, v_i_3047_);
if (!lean_is_scalar(v_a_3067_))
{
lean_object* v_val_3068_; uint8_t v_a_3070_; lean_object* v___f_3073_; lean_object* v___f_3074_; 
v_val_3068_ = lean_ctor_get(v_a_3067_, 0);
v___f_3073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0));
lean_inc(v_snd_3053_);
v___f_3074_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3074_, 0, v_snd_3053_);
if (lean_obj_tag(v_val_3068_) == 0)
{
lean_object* v_type_3075_; lean_object* v___x_3076_; uint8_t v_fst_3078_; lean_object* v_mctx_3079_; lean_object* v___y_3095_; lean_object* v_mctx_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; 
v_type_3075_ = lean_ctor_get(v_val_3068_, 3);
v___x_3076_ = lean_st_ref_get(v___y_3049_);
v_mctx_3100_ = lean_ctor_get(v___x_3076_, 0);
lean_inc_ref_n(v_mctx_3100_, 2);
lean_dec(v___x_3076_);
v___x_3101_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3102_, 0, v___x_3101_);
lean_ctor_set(v___x_3102_, 1, v_mctx_3100_);
v___x_3103_ = l_Lean_Expr_hasFVar(v_type_3075_);
if (v___x_3103_ == 0)
{
uint8_t v___x_3104_; 
v___x_3104_ = l_Lean_Expr_hasMVar(v_type_3075_);
if (v___x_3104_ == 0)
{
lean_dec_ref_known(v___x_3102_, 2);
lean_dec_ref(v___f_3074_);
v_fst_3078_ = v___x_3104_;
v_mctx_3079_ = v_mctx_3100_;
goto v___jp_3077_;
}
else
{
lean_object* v___x_3105_; 
lean_dec_ref(v_mctx_3100_);
lean_inc_ref(v_type_3075_);
v___x_3105_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3075_, v___x_3102_);
v___y_3095_ = v___x_3105_;
goto v___jp_3094_;
}
}
else
{
lean_object* v___x_3106_; 
lean_dec_ref(v_mctx_3100_);
lean_inc_ref(v_type_3075_);
v___x_3106_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3075_, v___x_3102_);
v___y_3095_ = v___x_3106_;
goto v___jp_3094_;
}
v___jp_3077_:
{
lean_object* v___x_3080_; lean_object* v_cache_3081_; lean_object* v_zetaDeltaFVarIds_3082_; lean_object* v_postponed_3083_; lean_object* v_diag_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3092_; 
v___x_3080_ = lean_st_ref_take(v___y_3049_);
v_cache_3081_ = lean_ctor_get(v___x_3080_, 1);
v_zetaDeltaFVarIds_3082_ = lean_ctor_get(v___x_3080_, 2);
v_postponed_3083_ = lean_ctor_get(v___x_3080_, 3);
v_diag_3084_ = lean_ctor_get(v___x_3080_, 4);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___x_3080_);
if (v_isSharedCheck_3092_ == 0)
{
lean_object* v_unused_3093_; 
v_unused_3093_ = lean_ctor_get(v___x_3080_, 0);
lean_dec(v_unused_3093_);
v___x_3086_ = v___x_3080_;
v_isShared_3087_ = v_isSharedCheck_3092_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_diag_3084_);
lean_inc(v_postponed_3083_);
lean_inc(v_zetaDeltaFVarIds_3082_);
lean_inc(v_cache_3081_);
lean_dec(v___x_3080_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3092_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3089_; 
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 0, v_mctx_3079_);
v___x_3089_ = v___x_3086_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_mctx_3079_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_cache_3081_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_zetaDeltaFVarIds_3082_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v_postponed_3083_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_diag_3084_);
v___x_3089_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
lean_object* v___x_3090_; 
v___x_3090_ = lean_st_ref_put(v___y_3049_, v___x_3089_);
v_a_3070_ = v_fst_3078_;
goto v___jp_3069_;
}
}
}
v___jp_3094_:
{
lean_object* v_snd_3096_; lean_object* v_fst_3097_; lean_object* v_mctx_3098_; uint8_t v___x_3099_; 
v_snd_3096_ = lean_ctor_get(v___y_3095_, 1);
lean_inc(v_snd_3096_);
v_fst_3097_ = lean_ctor_get(v___y_3095_, 0);
lean_inc(v_fst_3097_);
lean_dec_ref(v___y_3095_);
v_mctx_3098_ = lean_ctor_get(v_snd_3096_, 1);
lean_inc_ref(v_mctx_3098_);
lean_dec(v_snd_3096_);
v___x_3099_ = lean_unbox(v_fst_3097_);
lean_dec(v_fst_3097_);
v_fst_3078_ = v___x_3099_;
v_mctx_3079_ = v_mctx_3098_;
goto v___jp_3077_;
}
}
else
{
uint8_t v_nondep_3107_; 
v_nondep_3107_ = lean_ctor_get_uint8(v_val_3068_, sizeof(void*)*5);
if (v_nondep_3107_ == 0)
{
lean_object* v_type_3108_; lean_object* v_value_3109_; lean_object* v___x_3110_; uint8_t v_fst_3112_; lean_object* v_snd_3113_; lean_object* v___y_3130_; lean_object* v_snd_3135_; lean_object* v___y_3141_; lean_object* v_mctx_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; uint8_t v___x_3150_; 
v_type_3108_ = lean_ctor_get(v_val_3068_, 3);
v_value_3109_ = lean_ctor_get(v_val_3068_, 4);
v___x_3110_ = lean_st_ref_get(v___y_3049_);
v_mctx_3147_ = lean_ctor_get(v___x_3110_, 0);
lean_inc_ref(v_mctx_3147_);
lean_dec(v___x_3110_);
v___x_3148_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3148_);
lean_ctor_set(v___x_3149_, 1, v_mctx_3147_);
v___x_3150_ = l_Lean_Expr_hasFVar(v_type_3108_);
if (v___x_3150_ == 0)
{
uint8_t v___x_3151_; 
v___x_3151_ = l_Lean_Expr_hasMVar(v_type_3108_);
if (v___x_3151_ == 0)
{
v_snd_3135_ = v___x_3149_;
goto v___jp_3134_;
}
else
{
lean_object* v___x_3152_; 
lean_inc_ref(v_type_3108_);
lean_inc_ref(v___f_3074_);
v___x_3152_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3108_, v___x_3149_);
v___y_3141_ = v___x_3152_;
goto v___jp_3140_;
}
}
else
{
lean_object* v___x_3153_; 
lean_inc_ref(v_type_3108_);
lean_inc_ref(v___f_3074_);
v___x_3153_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3108_, v___x_3149_);
v___y_3141_ = v___x_3153_;
goto v___jp_3140_;
}
v___jp_3111_:
{
lean_object* v_mctx_3114_; lean_object* v___x_3115_; lean_object* v_cache_3116_; lean_object* v_zetaDeltaFVarIds_3117_; lean_object* v_postponed_3118_; lean_object* v_diag_3119_; lean_object* v___x_3121_; uint8_t v_isShared_3122_; uint8_t v_isSharedCheck_3127_; 
v_mctx_3114_ = lean_ctor_get(v_snd_3113_, 1);
lean_inc_ref(v_mctx_3114_);
lean_dec_ref(v_snd_3113_);
v___x_3115_ = lean_st_ref_take(v___y_3049_);
v_cache_3116_ = lean_ctor_get(v___x_3115_, 1);
v_zetaDeltaFVarIds_3117_ = lean_ctor_get(v___x_3115_, 2);
v_postponed_3118_ = lean_ctor_get(v___x_3115_, 3);
v_diag_3119_ = lean_ctor_get(v___x_3115_, 4);
v_isSharedCheck_3127_ = !lean_is_exclusive(v___x_3115_);
if (v_isSharedCheck_3127_ == 0)
{
lean_object* v_unused_3128_; 
v_unused_3128_ = lean_ctor_get(v___x_3115_, 0);
lean_dec(v_unused_3128_);
v___x_3121_ = v___x_3115_;
v_isShared_3122_ = v_isSharedCheck_3127_;
goto v_resetjp_3120_;
}
else
{
lean_inc(v_diag_3119_);
lean_inc(v_postponed_3118_);
lean_inc(v_zetaDeltaFVarIds_3117_);
lean_inc(v_cache_3116_);
lean_dec(v___x_3115_);
v___x_3121_ = lean_box(0);
v_isShared_3122_ = v_isSharedCheck_3127_;
goto v_resetjp_3120_;
}
v_resetjp_3120_:
{
lean_object* v___x_3124_; 
if (v_isShared_3122_ == 0)
{
lean_ctor_set(v___x_3121_, 0, v_mctx_3114_);
v___x_3124_ = v___x_3121_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v_mctx_3114_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_cache_3116_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_zetaDeltaFVarIds_3117_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_postponed_3118_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v_diag_3119_);
v___x_3124_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3125_; 
v___x_3125_ = lean_st_ref_put(v___y_3049_, v___x_3124_);
v_a_3070_ = v_fst_3112_;
goto v___jp_3069_;
}
}
}
v___jp_3129_:
{
lean_object* v_fst_3131_; lean_object* v_snd_3132_; uint8_t v___x_3133_; 
v_fst_3131_ = lean_ctor_get(v___y_3130_, 0);
lean_inc(v_fst_3131_);
v_snd_3132_ = lean_ctor_get(v___y_3130_, 1);
lean_inc(v_snd_3132_);
lean_dec_ref(v___y_3130_);
v___x_3133_ = lean_unbox(v_fst_3131_);
lean_dec(v_fst_3131_);
v_fst_3112_ = v___x_3133_;
v_snd_3113_ = v_snd_3132_;
goto v___jp_3111_;
}
v___jp_3134_:
{
uint8_t v___x_3136_; 
v___x_3136_ = l_Lean_Expr_hasFVar(v_value_3109_);
if (v___x_3136_ == 0)
{
uint8_t v___x_3137_; 
v___x_3137_ = l_Lean_Expr_hasMVar(v_value_3109_);
if (v___x_3137_ == 0)
{
lean_dec_ref(v___f_3074_);
v_fst_3112_ = v___x_3137_;
v_snd_3113_ = v_snd_3135_;
goto v___jp_3111_;
}
else
{
lean_object* v___x_3138_; 
lean_inc_ref(v_value_3109_);
v___x_3138_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_value_3109_, v_snd_3135_);
v___y_3130_ = v___x_3138_;
goto v___jp_3129_;
}
}
else
{
lean_object* v___x_3139_; 
lean_inc_ref(v_value_3109_);
v___x_3139_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_value_3109_, v_snd_3135_);
v___y_3130_ = v___x_3139_;
goto v___jp_3129_;
}
}
v___jp_3140_:
{
lean_object* v_fst_3142_; uint8_t v___x_3143_; 
v_fst_3142_ = lean_ctor_get(v___y_3141_, 0);
v___x_3143_ = lean_unbox(v_fst_3142_);
if (v___x_3143_ == 0)
{
lean_object* v_snd_3144_; 
v_snd_3144_ = lean_ctor_get(v___y_3141_, 1);
lean_inc(v_snd_3144_);
lean_dec_ref(v___y_3141_);
v_snd_3135_ = v_snd_3144_;
goto v___jp_3134_;
}
else
{
lean_object* v_snd_3145_; uint8_t v___x_3146_; 
lean_inc(v_fst_3142_);
lean_dec_ref(v___f_3074_);
v_snd_3145_ = lean_ctor_get(v___y_3141_, 1);
lean_inc(v_snd_3145_);
lean_dec_ref(v___y_3141_);
v___x_3146_ = lean_unbox(v_fst_3142_);
lean_dec(v_fst_3142_);
v_fst_3112_ = v___x_3146_;
v_snd_3113_ = v_snd_3145_;
goto v___jp_3111_;
}
}
}
else
{
lean_object* v_type_3154_; lean_object* v___x_3155_; uint8_t v_fst_3157_; lean_object* v_mctx_3158_; lean_object* v___y_3174_; lean_object* v_mctx_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; uint8_t v___x_3182_; 
v_type_3154_ = lean_ctor_get(v_val_3068_, 3);
v___x_3155_ = lean_st_ref_get(v___y_3049_);
v_mctx_3179_ = lean_ctor_get(v___x_3155_, 0);
lean_inc_ref_n(v_mctx_3179_, 2);
lean_dec(v___x_3155_);
v___x_3180_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
lean_ctor_set(v___x_3181_, 1, v_mctx_3179_);
v___x_3182_ = l_Lean_Expr_hasFVar(v_type_3154_);
if (v___x_3182_ == 0)
{
uint8_t v___x_3183_; 
v___x_3183_ = l_Lean_Expr_hasMVar(v_type_3154_);
if (v___x_3183_ == 0)
{
lean_dec_ref_known(v___x_3181_, 2);
lean_dec_ref(v___f_3074_);
v_fst_3157_ = v___x_3183_;
v_mctx_3158_ = v_mctx_3179_;
goto v___jp_3156_;
}
else
{
lean_object* v___x_3184_; 
lean_dec_ref(v_mctx_3179_);
lean_inc_ref(v_type_3154_);
v___x_3184_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3154_, v___x_3181_);
v___y_3174_ = v___x_3184_;
goto v___jp_3173_;
}
}
else
{
lean_object* v___x_3185_; 
lean_dec_ref(v_mctx_3179_);
lean_inc_ref(v_type_3154_);
v___x_3185_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3074_, v___f_3073_, v_type_3154_, v___x_3181_);
v___y_3174_ = v___x_3185_;
goto v___jp_3173_;
}
v___jp_3156_:
{
lean_object* v___x_3159_; lean_object* v_cache_3160_; lean_object* v_zetaDeltaFVarIds_3161_; lean_object* v_postponed_3162_; lean_object* v_diag_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3171_; 
v___x_3159_ = lean_st_ref_take(v___y_3049_);
v_cache_3160_ = lean_ctor_get(v___x_3159_, 1);
v_zetaDeltaFVarIds_3161_ = lean_ctor_get(v___x_3159_, 2);
v_postponed_3162_ = lean_ctor_get(v___x_3159_, 3);
v_diag_3163_ = lean_ctor_get(v___x_3159_, 4);
v_isSharedCheck_3171_ = !lean_is_exclusive(v___x_3159_);
if (v_isSharedCheck_3171_ == 0)
{
lean_object* v_unused_3172_; 
v_unused_3172_ = lean_ctor_get(v___x_3159_, 0);
lean_dec(v_unused_3172_);
v___x_3165_ = v___x_3159_;
v_isShared_3166_ = v_isSharedCheck_3171_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_diag_3163_);
lean_inc(v_postponed_3162_);
lean_inc(v_zetaDeltaFVarIds_3161_);
lean_inc(v_cache_3160_);
lean_dec(v___x_3159_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3171_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v___x_3168_; 
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 0, v_mctx_3158_);
v___x_3168_ = v___x_3165_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v_mctx_3158_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v_cache_3160_);
lean_ctor_set(v_reuseFailAlloc_3170_, 2, v_zetaDeltaFVarIds_3161_);
lean_ctor_set(v_reuseFailAlloc_3170_, 3, v_postponed_3162_);
lean_ctor_set(v_reuseFailAlloc_3170_, 4, v_diag_3163_);
v___x_3168_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
lean_object* v___x_3169_; 
v___x_3169_ = lean_st_ref_put(v___y_3049_, v___x_3168_);
v_a_3070_ = v_fst_3157_;
goto v___jp_3069_;
}
}
}
v___jp_3173_:
{
lean_object* v_snd_3175_; lean_object* v_fst_3176_; lean_object* v_mctx_3177_; uint8_t v___x_3178_; 
v_snd_3175_ = lean_ctor_get(v___y_3174_, 1);
lean_inc(v_snd_3175_);
v_fst_3176_ = lean_ctor_get(v___y_3174_, 0);
lean_inc(v_fst_3176_);
lean_dec_ref(v___y_3174_);
v_mctx_3177_ = lean_ctor_get(v_snd_3175_, 1);
lean_inc_ref(v_mctx_3177_);
lean_dec(v_snd_3175_);
v___x_3178_ = lean_unbox(v_fst_3176_);
lean_dec(v_fst_3176_);
v_fst_3157_ = v___x_3178_;
v_mctx_3158_ = v_mctx_3177_;
goto v___jp_3156_;
}
}
}
v___jp_3069_:
{
if (v_a_3070_ == 0)
{
v_a_3059_ = v_snd_3053_;
goto v___jp_3058_;
}
else
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3071_ = l_Lean_LocalDecl_fvarId(v_val_3068_);
v___x_3072_ = lean_array_push(v_snd_3053_, v___x_3071_);
v_a_3059_ = v___x_3072_;
goto v___jp_3058_;
}
}
}
else
{
v_a_3059_ = v_snd_3053_;
goto v___jp_3058_;
}
v___jp_3058_:
{
lean_object* v___x_3061_; 
if (v_isShared_3056_ == 0)
{
lean_ctor_set(v___x_3055_, 1, v_a_3059_);
lean_ctor_set(v___x_3055_, 0, v___x_3057_);
v___x_3061_ = v___x_3055_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v___x_3057_);
lean_ctor_set(v_reuseFailAlloc_3066_, 1, v_a_3059_);
v___x_3061_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
size_t v___x_3062_; size_t v___x_3063_; 
v___x_3062_ = ((size_t)1ULL);
v___x_3063_ = lean_usize_add(v_i_3047_, v___x_3062_);
v_i_3047_ = v___x_3063_;
v_b_3048_ = v___x_3061_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_as_3188_, lean_object* v_sz_3189_, lean_object* v_i_3190_, lean_object* v_b_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_){
_start:
{
size_t v_sz_boxed_3194_; size_t v_i_boxed_3195_; lean_object* v_res_3196_; 
v_sz_boxed_3194_ = lean_unbox_usize(v_sz_3189_);
lean_dec(v_sz_3189_);
v_i_boxed_3195_ = lean_unbox_usize(v_i_3190_);
lean_dec(v_i_3190_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg(v_as_3188_, v_sz_boxed_3194_, v_i_boxed_3195_, v_b_3191_, v___y_3192_);
v_res_3196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3196_, 0, _res.v0);
}
lean_dec(v___y_3192_);
lean_dec_ref(v_as_3188_);
return v_res_3196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4(lean_object* v_as_3197_, size_t v_sz_3198_, size_t v_i_3199_, lean_object* v_b_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_){
_start:
{
uint8_t v___x_3206_; 
v___x_3206_ = lean_usize_dec_lt(v_i_3199_, v_sz_3198_);
if (v___x_3206_ == 0)
{
uint8_t v_tag_3207_; 
v_tag_3207_ = 0;
struct lean_results_1 _res = {v_b_3200_, v_tag_3207_};
return _res;
}
else
{
lean_object* v_snd_3208_; lean_object* v___x_3210_; uint8_t v_isShared_3211_; uint8_t v_isSharedCheck_3341_; 
v_snd_3208_ = lean_ctor_get(v_b_3200_, 1);
v_isSharedCheck_3341_ = !lean_is_exclusive(v_b_3200_);
if (v_isSharedCheck_3341_ == 0)
{
lean_object* v_unused_3342_; 
v_unused_3342_ = lean_ctor_get(v_b_3200_, 0);
lean_dec(v_unused_3342_);
v___x_3210_ = v_b_3200_;
v_isShared_3211_ = v_isSharedCheck_3341_;
goto v_resetjp_3209_;
}
else
{
lean_inc(v_snd_3208_);
lean_dec(v_b_3200_);
v___x_3210_ = lean_box(0);
v_isShared_3211_ = v_isSharedCheck_3341_;
goto v_resetjp_3209_;
}
v_resetjp_3209_:
{
lean_object* v___x_3212_; lean_object* v_a_3214_; lean_object* v_a_3222_; 
v___x_3212_ = lean_box(0);
v_a_3222_ = lean_array_uget_borrowed(v_as_3197_, v_i_3199_);
if (!lean_is_scalar(v_a_3222_))
{
lean_object* v_val_3223_; uint8_t v_a_3225_; lean_object* v___f_3228_; lean_object* v___f_3229_; 
v_val_3223_ = lean_ctor_get(v_a_3222_, 0);
v___f_3228_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0));
lean_inc(v_snd_3208_);
v___f_3229_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3229_, 0, v_snd_3208_);
if (lean_obj_tag(v_val_3223_) == 0)
{
lean_object* v_type_3230_; lean_object* v___x_3231_; uint8_t v_fst_3233_; lean_object* v_mctx_3234_; lean_object* v___y_3250_; lean_object* v_mctx_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; uint8_t v___x_3258_; 
v_type_3230_ = lean_ctor_get(v_val_3223_, 3);
v___x_3231_ = lean_st_ref_get(v___y_3202_);
v_mctx_3255_ = lean_ctor_get(v___x_3231_, 0);
lean_inc_ref_n(v_mctx_3255_, 2);
lean_dec(v___x_3231_);
v___x_3256_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3256_);
lean_ctor_set(v___x_3257_, 1, v_mctx_3255_);
v___x_3258_ = l_Lean_Expr_hasFVar(v_type_3230_);
if (v___x_3258_ == 0)
{
uint8_t v___x_3259_; 
v___x_3259_ = l_Lean_Expr_hasMVar(v_type_3230_);
if (v___x_3259_ == 0)
{
lean_dec_ref_known(v___x_3257_, 2);
lean_dec_ref(v___f_3229_);
v_fst_3233_ = v___x_3259_;
v_mctx_3234_ = v_mctx_3255_;
goto v___jp_3232_;
}
else
{
lean_object* v___x_3260_; 
lean_dec_ref(v_mctx_3255_);
lean_inc_ref(v_type_3230_);
v___x_3260_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3230_, v___x_3257_);
v___y_3250_ = v___x_3260_;
goto v___jp_3249_;
}
}
else
{
lean_object* v___x_3261_; 
lean_dec_ref(v_mctx_3255_);
lean_inc_ref(v_type_3230_);
v___x_3261_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3230_, v___x_3257_);
v___y_3250_ = v___x_3261_;
goto v___jp_3249_;
}
v___jp_3232_:
{
lean_object* v___x_3235_; lean_object* v_cache_3236_; lean_object* v_zetaDeltaFVarIds_3237_; lean_object* v_postponed_3238_; lean_object* v_diag_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3247_; 
v___x_3235_ = lean_st_ref_take(v___y_3202_);
v_cache_3236_ = lean_ctor_get(v___x_3235_, 1);
v_zetaDeltaFVarIds_3237_ = lean_ctor_get(v___x_3235_, 2);
v_postponed_3238_ = lean_ctor_get(v___x_3235_, 3);
v_diag_3239_ = lean_ctor_get(v___x_3235_, 4);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___x_3235_);
if (v_isSharedCheck_3247_ == 0)
{
lean_object* v_unused_3248_; 
v_unused_3248_ = lean_ctor_get(v___x_3235_, 0);
lean_dec(v_unused_3248_);
v___x_3241_ = v___x_3235_;
v_isShared_3242_ = v_isSharedCheck_3247_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_diag_3239_);
lean_inc(v_postponed_3238_);
lean_inc(v_zetaDeltaFVarIds_3237_);
lean_inc(v_cache_3236_);
lean_dec(v___x_3235_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3247_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v___x_3244_; 
if (v_isShared_3242_ == 0)
{
lean_ctor_set(v___x_3241_, 0, v_mctx_3234_);
v___x_3244_ = v___x_3241_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_mctx_3234_);
lean_ctor_set(v_reuseFailAlloc_3246_, 1, v_cache_3236_);
lean_ctor_set(v_reuseFailAlloc_3246_, 2, v_zetaDeltaFVarIds_3237_);
lean_ctor_set(v_reuseFailAlloc_3246_, 3, v_postponed_3238_);
lean_ctor_set(v_reuseFailAlloc_3246_, 4, v_diag_3239_);
v___x_3244_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
lean_object* v___x_3245_; 
v___x_3245_ = lean_st_ref_put(v___y_3202_, v___x_3244_);
v_a_3225_ = v_fst_3233_;
goto v___jp_3224_;
}
}
}
v___jp_3249_:
{
lean_object* v_snd_3251_; lean_object* v_fst_3252_; lean_object* v_mctx_3253_; uint8_t v___x_3254_; 
v_snd_3251_ = lean_ctor_get(v___y_3250_, 1);
lean_inc(v_snd_3251_);
v_fst_3252_ = lean_ctor_get(v___y_3250_, 0);
lean_inc(v_fst_3252_);
lean_dec_ref(v___y_3250_);
v_mctx_3253_ = lean_ctor_get(v_snd_3251_, 1);
lean_inc_ref(v_mctx_3253_);
lean_dec(v_snd_3251_);
v___x_3254_ = lean_unbox(v_fst_3252_);
lean_dec(v_fst_3252_);
v_fst_3233_ = v___x_3254_;
v_mctx_3234_ = v_mctx_3253_;
goto v___jp_3232_;
}
}
else
{
uint8_t v_nondep_3262_; 
v_nondep_3262_ = lean_ctor_get_uint8(v_val_3223_, sizeof(void*)*5);
if (v_nondep_3262_ == 0)
{
lean_object* v_type_3263_; lean_object* v_value_3264_; lean_object* v___x_3265_; uint8_t v_fst_3267_; lean_object* v_snd_3268_; lean_object* v___y_3285_; lean_object* v_snd_3290_; lean_object* v___y_3296_; lean_object* v_mctx_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v_type_3263_ = lean_ctor_get(v_val_3223_, 3);
v_value_3264_ = lean_ctor_get(v_val_3223_, 4);
v___x_3265_ = lean_st_ref_get(v___y_3202_);
v_mctx_3302_ = lean_ctor_get(v___x_3265_, 0);
lean_inc_ref(v_mctx_3302_);
lean_dec(v___x_3265_);
v___x_3303_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3304_, 0, v___x_3303_);
lean_ctor_set(v___x_3304_, 1, v_mctx_3302_);
v___x_3305_ = l_Lean_Expr_hasFVar(v_type_3263_);
if (v___x_3305_ == 0)
{
uint8_t v___x_3306_; 
v___x_3306_ = l_Lean_Expr_hasMVar(v_type_3263_);
if (v___x_3306_ == 0)
{
v_snd_3290_ = v___x_3304_;
goto v___jp_3289_;
}
else
{
lean_object* v___x_3307_; 
lean_inc_ref(v_type_3263_);
lean_inc_ref(v___f_3229_);
v___x_3307_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3263_, v___x_3304_);
v___y_3296_ = v___x_3307_;
goto v___jp_3295_;
}
}
else
{
lean_object* v___x_3308_; 
lean_inc_ref(v_type_3263_);
lean_inc_ref(v___f_3229_);
v___x_3308_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3263_, v___x_3304_);
v___y_3296_ = v___x_3308_;
goto v___jp_3295_;
}
v___jp_3266_:
{
lean_object* v_mctx_3269_; lean_object* v___x_3270_; lean_object* v_cache_3271_; lean_object* v_zetaDeltaFVarIds_3272_; lean_object* v_postponed_3273_; lean_object* v_diag_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3282_; 
v_mctx_3269_ = lean_ctor_get(v_snd_3268_, 1);
lean_inc_ref(v_mctx_3269_);
lean_dec_ref(v_snd_3268_);
v___x_3270_ = lean_st_ref_take(v___y_3202_);
v_cache_3271_ = lean_ctor_get(v___x_3270_, 1);
v_zetaDeltaFVarIds_3272_ = lean_ctor_get(v___x_3270_, 2);
v_postponed_3273_ = lean_ctor_get(v___x_3270_, 3);
v_diag_3274_ = lean_ctor_get(v___x_3270_, 4);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3270_);
if (v_isSharedCheck_3282_ == 0)
{
lean_object* v_unused_3283_; 
v_unused_3283_ = lean_ctor_get(v___x_3270_, 0);
lean_dec(v_unused_3283_);
v___x_3276_ = v___x_3270_;
v_isShared_3277_ = v_isSharedCheck_3282_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_diag_3274_);
lean_inc(v_postponed_3273_);
lean_inc(v_zetaDeltaFVarIds_3272_);
lean_inc(v_cache_3271_);
lean_dec(v___x_3270_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3282_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
lean_ctor_set(v___x_3276_, 0, v_mctx_3269_);
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v_mctx_3269_);
lean_ctor_set(v_reuseFailAlloc_3281_, 1, v_cache_3271_);
lean_ctor_set(v_reuseFailAlloc_3281_, 2, v_zetaDeltaFVarIds_3272_);
lean_ctor_set(v_reuseFailAlloc_3281_, 3, v_postponed_3273_);
lean_ctor_set(v_reuseFailAlloc_3281_, 4, v_diag_3274_);
v___x_3279_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
lean_object* v___x_3280_; 
v___x_3280_ = lean_st_ref_put(v___y_3202_, v___x_3279_);
v_a_3225_ = v_fst_3267_;
goto v___jp_3224_;
}
}
}
v___jp_3284_:
{
lean_object* v_fst_3286_; lean_object* v_snd_3287_; uint8_t v___x_3288_; 
v_fst_3286_ = lean_ctor_get(v___y_3285_, 0);
lean_inc(v_fst_3286_);
v_snd_3287_ = lean_ctor_get(v___y_3285_, 1);
lean_inc(v_snd_3287_);
lean_dec_ref(v___y_3285_);
v___x_3288_ = lean_unbox(v_fst_3286_);
lean_dec(v_fst_3286_);
v_fst_3267_ = v___x_3288_;
v_snd_3268_ = v_snd_3287_;
goto v___jp_3266_;
}
v___jp_3289_:
{
uint8_t v___x_3291_; 
v___x_3291_ = l_Lean_Expr_hasFVar(v_value_3264_);
if (v___x_3291_ == 0)
{
uint8_t v___x_3292_; 
v___x_3292_ = l_Lean_Expr_hasMVar(v_value_3264_);
if (v___x_3292_ == 0)
{
lean_dec_ref(v___f_3229_);
v_fst_3267_ = v___x_3292_;
v_snd_3268_ = v_snd_3290_;
goto v___jp_3266_;
}
else
{
lean_object* v___x_3293_; 
lean_inc_ref(v_value_3264_);
v___x_3293_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_value_3264_, v_snd_3290_);
v___y_3285_ = v___x_3293_;
goto v___jp_3284_;
}
}
else
{
lean_object* v___x_3294_; 
lean_inc_ref(v_value_3264_);
v___x_3294_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_value_3264_, v_snd_3290_);
v___y_3285_ = v___x_3294_;
goto v___jp_3284_;
}
}
v___jp_3295_:
{
lean_object* v_fst_3297_; uint8_t v___x_3298_; 
v_fst_3297_ = lean_ctor_get(v___y_3296_, 0);
v___x_3298_ = lean_unbox(v_fst_3297_);
if (v___x_3298_ == 0)
{
lean_object* v_snd_3299_; 
v_snd_3299_ = lean_ctor_get(v___y_3296_, 1);
lean_inc(v_snd_3299_);
lean_dec_ref(v___y_3296_);
v_snd_3290_ = v_snd_3299_;
goto v___jp_3289_;
}
else
{
lean_object* v_snd_3300_; uint8_t v___x_3301_; 
lean_inc(v_fst_3297_);
lean_dec_ref(v___f_3229_);
v_snd_3300_ = lean_ctor_get(v___y_3296_, 1);
lean_inc(v_snd_3300_);
lean_dec_ref(v___y_3296_);
v___x_3301_ = lean_unbox(v_fst_3297_);
lean_dec(v_fst_3297_);
v_fst_3267_ = v___x_3301_;
v_snd_3268_ = v_snd_3300_;
goto v___jp_3266_;
}
}
}
else
{
lean_object* v_type_3309_; lean_object* v___x_3310_; uint8_t v_fst_3312_; lean_object* v_mctx_3313_; lean_object* v___y_3329_; lean_object* v_mctx_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; uint8_t v___x_3337_; 
v_type_3309_ = lean_ctor_get(v_val_3223_, 3);
v___x_3310_ = lean_st_ref_get(v___y_3202_);
v_mctx_3334_ = lean_ctor_get(v___x_3310_, 0);
lean_inc_ref_n(v_mctx_3334_, 2);
lean_dec(v___x_3310_);
v___x_3335_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3336_, 0, v___x_3335_);
lean_ctor_set(v___x_3336_, 1, v_mctx_3334_);
v___x_3337_ = l_Lean_Expr_hasFVar(v_type_3309_);
if (v___x_3337_ == 0)
{
uint8_t v___x_3338_; 
v___x_3338_ = l_Lean_Expr_hasMVar(v_type_3309_);
if (v___x_3338_ == 0)
{
lean_dec_ref_known(v___x_3336_, 2);
lean_dec_ref(v___f_3229_);
v_fst_3312_ = v___x_3338_;
v_mctx_3313_ = v_mctx_3334_;
goto v___jp_3311_;
}
else
{
lean_object* v___x_3339_; 
lean_dec_ref(v_mctx_3334_);
lean_inc_ref(v_type_3309_);
v___x_3339_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3309_, v___x_3336_);
v___y_3329_ = v___x_3339_;
goto v___jp_3328_;
}
}
else
{
lean_object* v___x_3340_; 
lean_dec_ref(v_mctx_3334_);
lean_inc_ref(v_type_3309_);
v___x_3340_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3229_, v___f_3228_, v_type_3309_, v___x_3336_);
v___y_3329_ = v___x_3340_;
goto v___jp_3328_;
}
v___jp_3311_:
{
lean_object* v___x_3314_; lean_object* v_cache_3315_; lean_object* v_zetaDeltaFVarIds_3316_; lean_object* v_postponed_3317_; lean_object* v_diag_3318_; lean_object* v___x_3320_; uint8_t v_isShared_3321_; uint8_t v_isSharedCheck_3326_; 
v___x_3314_ = lean_st_ref_take(v___y_3202_);
v_cache_3315_ = lean_ctor_get(v___x_3314_, 1);
v_zetaDeltaFVarIds_3316_ = lean_ctor_get(v___x_3314_, 2);
v_postponed_3317_ = lean_ctor_get(v___x_3314_, 3);
v_diag_3318_ = lean_ctor_get(v___x_3314_, 4);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3326_ == 0)
{
lean_object* v_unused_3327_; 
v_unused_3327_ = lean_ctor_get(v___x_3314_, 0);
lean_dec(v_unused_3327_);
v___x_3320_ = v___x_3314_;
v_isShared_3321_ = v_isSharedCheck_3326_;
goto v_resetjp_3319_;
}
else
{
lean_inc(v_diag_3318_);
lean_inc(v_postponed_3317_);
lean_inc(v_zetaDeltaFVarIds_3316_);
lean_inc(v_cache_3315_);
lean_dec(v___x_3314_);
v___x_3320_ = lean_box(0);
v_isShared_3321_ = v_isSharedCheck_3326_;
goto v_resetjp_3319_;
}
v_resetjp_3319_:
{
lean_object* v___x_3323_; 
if (v_isShared_3321_ == 0)
{
lean_ctor_set(v___x_3320_, 0, v_mctx_3313_);
v___x_3323_ = v___x_3320_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v_mctx_3313_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_cache_3315_);
lean_ctor_set(v_reuseFailAlloc_3325_, 2, v_zetaDeltaFVarIds_3316_);
lean_ctor_set(v_reuseFailAlloc_3325_, 3, v_postponed_3317_);
lean_ctor_set(v_reuseFailAlloc_3325_, 4, v_diag_3318_);
v___x_3323_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
lean_object* v___x_3324_; 
v___x_3324_ = lean_st_ref_put(v___y_3202_, v___x_3323_);
v_a_3225_ = v_fst_3312_;
goto v___jp_3224_;
}
}
}
v___jp_3328_:
{
lean_object* v_snd_3330_; lean_object* v_fst_3331_; lean_object* v_mctx_3332_; uint8_t v___x_3333_; 
v_snd_3330_ = lean_ctor_get(v___y_3329_, 1);
lean_inc(v_snd_3330_);
v_fst_3331_ = lean_ctor_get(v___y_3329_, 0);
lean_inc(v_fst_3331_);
lean_dec_ref(v___y_3329_);
v_mctx_3332_ = lean_ctor_get(v_snd_3330_, 1);
lean_inc_ref(v_mctx_3332_);
lean_dec(v_snd_3330_);
v___x_3333_ = lean_unbox(v_fst_3331_);
lean_dec(v_fst_3331_);
v_fst_3312_ = v___x_3333_;
v_mctx_3313_ = v_mctx_3332_;
goto v___jp_3311_;
}
}
}
v___jp_3224_:
{
if (v_a_3225_ == 0)
{
v_a_3214_ = v_snd_3208_;
goto v___jp_3213_;
}
else
{
lean_object* v___x_3226_; lean_object* v___x_3227_; 
v___x_3226_ = l_Lean_LocalDecl_fvarId(v_val_3223_);
v___x_3227_ = lean_array_push(v_snd_3208_, v___x_3226_);
v_a_3214_ = v___x_3227_;
goto v___jp_3213_;
}
}
}
else
{
v_a_3214_ = v_snd_3208_;
goto v___jp_3213_;
}
v___jp_3213_:
{
lean_object* v___x_3216_; 
if (v_isShared_3211_ == 0)
{
lean_ctor_set(v___x_3210_, 1, v_a_3214_);
lean_ctor_set(v___x_3210_, 0, v___x_3212_);
v___x_3216_ = v___x_3210_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3212_);
lean_ctor_set(v_reuseFailAlloc_3221_, 1, v_a_3214_);
v___x_3216_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
size_t v___x_3217_; size_t v___x_3218_; 
v___x_3217_ = ((size_t)1ULL);
v___x_3218_ = lean_usize_add(v_i_3199_, v___x_3217_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg(v_as_3197_, v_sz_3198_, v___x_3218_, v___x_3216_, v___y_3202_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4___boxed(lean_object* v_as_3343_, lean_object* v_sz_3344_, lean_object* v_i_3345_, lean_object* v_b_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_){
_start:
{
size_t v_sz_boxed_3352_; size_t v_i_boxed_3353_; lean_object* v_res_3354_; 
v_sz_boxed_3352_ = lean_unbox_usize(v_sz_3344_);
lean_dec(v_sz_3344_);
v_i_boxed_3353_ = lean_unbox_usize(v_i_3345_);
lean_dec(v_i_3345_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4(v_as_3343_, v_sz_boxed_3352_, v_i_boxed_3353_, v_b_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_);
v_res_3354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3354_, 0, _res.v0);
}
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec_ref(v_as_3343_);
return v_res_3354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2(lean_object* v_init_3355_, lean_object* v_n_3356_, lean_object* v_b_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_){
_start:
{
if (lean_ptr_tag(v_n_3356_) == 0)
{
lean_object* v_cs_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; size_t v_sz_3366_; size_t v___x_3367_; lean_object* v___y_3368_; uint8_t v___y_3369_; 
v_cs_3363_ = lean_ctor_get(v_n_3356_, 0);
v___x_3364_ = lean_box(0);
v___x_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3365_, 0, v___x_3364_);
lean_ctor_set(v___x_3365_, 1, v_b_3357_);
v_sz_3366_ = lean_array_size(v_cs_3363_);
v___x_3367_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3(v_init_3355_, v_cs_3363_, v_sz_3366_, v___x_3367_, v___x_3365_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
v___y_3368_ = _res.v0;
v___y_3369_ = _res.v1;
}
if (v___y_3369_ == 0)
{
lean_object* v_fst_3370_; 
v_fst_3370_ = lean_ctor_get(v___y_3368_, 0);
if (!lean_is_scalar(v_fst_3370_))
{
lean_object* v_val_3374_; uint8_t v_tag_3375_; 
lean_inc_ref(v_fst_3370_);
lean_dec(v___y_3368_);
v_val_3374_ = lean_ctor_get(v_fst_3370_, 0);
lean_inc(v_val_3374_);
lean_dec_ref_known(v_fst_3370_, 1);
v_tag_3375_ = 0;
struct lean_results_1 _res = {v_val_3374_, v_tag_3375_};
return _res;
}
else
{
lean_object* v_snd_3371_; lean_object* v___x_3372_; uint8_t v_tag_3373_; 
v_snd_3371_ = lean_ctor_get(v___y_3368_, 1);
lean_inc(v_snd_3371_);
lean_dec(v___y_3368_);
v___x_3372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3372_, 0, v_snd_3371_);
v_tag_3373_ = 0;
struct lean_results_1 _res = {v___x_3372_, v_tag_3373_};
return _res;
}
}
else
{
uint8_t v_tag_3376_; 
v_tag_3376_ = 1;
struct lean_results_1 _res = {v___y_3368_, v_tag_3376_};
return _res;
}
}
else
{
lean_object* v_vs_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; size_t v_sz_3380_; size_t v___x_3381_; lean_object* v___y_3382_; uint8_t v___y_3383_; 
v_vs_3377_ = lean_ctor_get(v_n_3356_, 0);
v___x_3378_ = lean_box(0);
v___x_3379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3378_);
lean_ctor_set(v___x_3379_, 1, v_b_3357_);
v_sz_3380_ = lean_array_size(v_vs_3377_);
v___x_3381_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4(v_vs_3377_, v_sz_3380_, v___x_3381_, v___x_3379_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
v___y_3382_ = _res.v0;
v___y_3383_ = _res.v1;
}
if (v___y_3383_ == 0)
{
lean_object* v_fst_3384_; 
v_fst_3384_ = lean_ctor_get(v___y_3382_, 0);
if (!lean_is_scalar(v_fst_3384_))
{
lean_object* v_val_3388_; uint8_t v_tag_3389_; 
lean_inc_ref(v_fst_3384_);
lean_dec(v___y_3382_);
v_val_3388_ = lean_ctor_get(v_fst_3384_, 0);
lean_inc(v_val_3388_);
lean_dec_ref_known(v_fst_3384_, 1);
v_tag_3389_ = 0;
struct lean_results_1 _res = {v_val_3388_, v_tag_3389_};
return _res;
}
else
{
lean_object* v_snd_3385_; lean_object* v___x_3386_; uint8_t v_tag_3387_; 
v_snd_3385_ = lean_ctor_get(v___y_3382_, 1);
lean_inc(v_snd_3385_);
lean_dec(v___y_3382_);
v___x_3386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3386_, 0, v_snd_3385_);
v_tag_3387_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3387_};
return _res;
}
}
else
{
uint8_t v_tag_3390_; 
v_tag_3390_ = 1;
struct lean_results_1 _res = {v___y_3382_, v_tag_3390_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3(lean_object* v_init_3391_, lean_object* v_as_3392_, size_t v_sz_3393_, size_t v_i_3394_, lean_object* v_b_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_){
_start:
{
uint8_t v___x_3401_; 
v___x_3401_ = lean_usize_dec_lt(v_i_3394_, v_sz_3393_);
if (v___x_3401_ == 0)
{
uint8_t v_tag_3402_; 
v_tag_3402_ = 0;
struct lean_results_1 _res = {v_b_3395_, v_tag_3402_};
return _res;
}
else
{
lean_object* v_snd_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3425_; 
v_snd_3403_ = lean_ctor_get(v_b_3395_, 1);
v_isSharedCheck_3425_ = !lean_is_exclusive(v_b_3395_);
if (v_isSharedCheck_3425_ == 0)
{
lean_object* v_unused_3426_; 
v_unused_3426_ = lean_ctor_get(v_b_3395_, 0);
lean_dec(v_unused_3426_);
v___x_3405_ = v_b_3395_;
v_isShared_3406_ = v_isSharedCheck_3425_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_snd_3403_);
lean_dec(v_b_3395_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3425_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v_a_3408_; lean_object* v___y_3409_; uint8_t v___y_3410_; 
v___x_3407_ = lean_box(0);
v_a_3408_ = lean_array_uget_borrowed(v_as_3392_, v_i_3394_);
lean_inc(v_snd_3403_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2(v_init_3391_, v_a_3408_, v_snd_3403_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
v___y_3409_ = _res.v0;
v___y_3410_ = _res.v1;
}
if (v___y_3410_ == 0)
{
if (lean_obj_tag(v___y_3409_) == 0)
{
lean_object* v___x_3411_; lean_object* v___x_3413_; 
v___x_3411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3411_, 0, v___y_3409_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 0, v___x_3411_);
v___x_3413_ = v___x_3405_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v___x_3411_);
lean_ctor_set(v_reuseFailAlloc_3415_, 1, v_snd_3403_);
v___x_3413_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
uint8_t v_tag_3414_; 
v_tag_3414_ = 0;
struct lean_results_1 _res = {v___x_3413_, v_tag_3414_};
return _res;
}
}
else
{
lean_object* v_a_3416_; lean_object* v___x_3418_; 
lean_dec(v_snd_3403_);
v_a_3416_ = lean_ctor_get(v___y_3409_, 0);
lean_inc(v_a_3416_);
lean_dec_ref_known(v___y_3409_, 1);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 1, v_a_3416_);
lean_ctor_set(v___x_3405_, 0, v___x_3407_);
v___x_3418_ = v___x_3405_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v___x_3407_);
lean_ctor_set(v_reuseFailAlloc_3423_, 1, v_a_3416_);
v___x_3418_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
size_t v___x_3419_; size_t v___x_3420_; 
v___x_3419_ = ((size_t)1ULL);
v___x_3420_ = lean_usize_add(v_i_3394_, v___x_3419_);
v_i_3394_ = v___x_3420_;
v_b_3395_ = v___x_3418_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3424_; 
lean_del_object(v___x_3405_);
lean_dec(v_snd_3403_);
v_tag_3424_ = 1;
struct lean_results_1 _res = {v___y_3409_, v_tag_3424_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3___boxed(lean_object* v_init_3427_, lean_object* v_as_3428_, lean_object* v_sz_3429_, lean_object* v_i_3430_, lean_object* v_b_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_){
_start:
{
size_t v_sz_boxed_3437_; size_t v_i_boxed_3438_; lean_object* v_res_3439_; 
v_sz_boxed_3437_ = lean_unbox_usize(v_sz_3429_);
lean_dec(v_sz_3429_);
v_i_boxed_3438_ = lean_unbox_usize(v_i_3430_);
lean_dec(v_i_3430_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__3(v_init_3427_, v_as_3428_, v_sz_boxed_3437_, v_i_boxed_3438_, v_b_3431_, v___y_3432_, v___y_3433_, v___y_3434_, v___y_3435_);
v_res_3439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3439_, 0, _res.v0);
}
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec(v___y_3433_);
lean_dec_ref(v___y_3432_);
lean_dec_ref(v_as_3428_);
lean_dec_ref(v_init_3427_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2___boxed(lean_object* v_init_3440_, lean_object* v_n_3441_, lean_object* v_b_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v_res_3448_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2(v_init_3440_, v_n_3441_, v_b_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
v_res_3448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3448_, 0, _res.v0);
}
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
lean_dec_ref(v_n_3441_);
lean_dec_ref(v_init_3440_);
return v_res_3448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg(lean_object* v_as_3449_, size_t v_sz_3450_, size_t v_i_3451_, lean_object* v_b_3452_, lean_object* v___y_3453_){
_start:
{
uint8_t v___x_3455_; 
v___x_3455_ = lean_usize_dec_lt(v_i_3451_, v_sz_3450_);
if (v___x_3455_ == 0)
{
uint8_t v_tag_3456_; 
v_tag_3456_ = 0;
struct lean_results_1 _res = {v_b_3452_, v_tag_3456_};
return _res;
}
else
{
lean_object* v_snd_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3590_; 
v_snd_3457_ = lean_ctor_get(v_b_3452_, 1);
v_isSharedCheck_3590_ = !lean_is_exclusive(v_b_3452_);
if (v_isSharedCheck_3590_ == 0)
{
lean_object* v_unused_3591_; 
v_unused_3591_ = lean_ctor_get(v_b_3452_, 0);
lean_dec(v_unused_3591_);
v___x_3459_ = v_b_3452_;
v_isShared_3460_ = v_isSharedCheck_3590_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_snd_3457_);
lean_dec(v_b_3452_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3590_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
lean_object* v___x_3461_; lean_object* v_a_3463_; lean_object* v_a_3471_; 
v___x_3461_ = lean_box(0);
v_a_3471_ = lean_array_uget_borrowed(v_as_3449_, v_i_3451_);
if (!lean_is_scalar(v_a_3471_))
{
lean_object* v_val_3472_; uint8_t v_a_3474_; lean_object* v___f_3477_; lean_object* v___f_3478_; 
v_val_3472_ = lean_ctor_get(v_a_3471_, 0);
v___f_3477_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0));
lean_inc(v_snd_3457_);
v___f_3478_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3478_, 0, v_snd_3457_);
if (lean_obj_tag(v_val_3472_) == 0)
{
lean_object* v_type_3479_; lean_object* v___x_3480_; uint8_t v_fst_3482_; lean_object* v_mctx_3483_; lean_object* v___y_3499_; lean_object* v_mctx_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; uint8_t v___x_3507_; 
v_type_3479_ = lean_ctor_get(v_val_3472_, 3);
v___x_3480_ = lean_st_ref_get(v___y_3453_);
v_mctx_3504_ = lean_ctor_get(v___x_3480_, 0);
lean_inc_ref_n(v_mctx_3504_, 2);
lean_dec(v___x_3480_);
v___x_3505_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
lean_ctor_set(v___x_3506_, 1, v_mctx_3504_);
v___x_3507_ = l_Lean_Expr_hasFVar(v_type_3479_);
if (v___x_3507_ == 0)
{
uint8_t v___x_3508_; 
v___x_3508_ = l_Lean_Expr_hasMVar(v_type_3479_);
if (v___x_3508_ == 0)
{
lean_dec_ref_known(v___x_3506_, 2);
lean_dec_ref(v___f_3478_);
v_fst_3482_ = v___x_3508_;
v_mctx_3483_ = v_mctx_3504_;
goto v___jp_3481_;
}
else
{
lean_object* v___x_3509_; 
lean_dec_ref(v_mctx_3504_);
lean_inc_ref(v_type_3479_);
v___x_3509_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3479_, v___x_3506_);
v___y_3499_ = v___x_3509_;
goto v___jp_3498_;
}
}
else
{
lean_object* v___x_3510_; 
lean_dec_ref(v_mctx_3504_);
lean_inc_ref(v_type_3479_);
v___x_3510_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3479_, v___x_3506_);
v___y_3499_ = v___x_3510_;
goto v___jp_3498_;
}
v___jp_3481_:
{
lean_object* v___x_3484_; lean_object* v_cache_3485_; lean_object* v_zetaDeltaFVarIds_3486_; lean_object* v_postponed_3487_; lean_object* v_diag_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3496_; 
v___x_3484_ = lean_st_ref_take(v___y_3453_);
v_cache_3485_ = lean_ctor_get(v___x_3484_, 1);
v_zetaDeltaFVarIds_3486_ = lean_ctor_get(v___x_3484_, 2);
v_postponed_3487_ = lean_ctor_get(v___x_3484_, 3);
v_diag_3488_ = lean_ctor_get(v___x_3484_, 4);
v_isSharedCheck_3496_ = !lean_is_exclusive(v___x_3484_);
if (v_isSharedCheck_3496_ == 0)
{
lean_object* v_unused_3497_; 
v_unused_3497_ = lean_ctor_get(v___x_3484_, 0);
lean_dec(v_unused_3497_);
v___x_3490_ = v___x_3484_;
v_isShared_3491_ = v_isSharedCheck_3496_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_diag_3488_);
lean_inc(v_postponed_3487_);
lean_inc(v_zetaDeltaFVarIds_3486_);
lean_inc(v_cache_3485_);
lean_dec(v___x_3484_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3496_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3493_; 
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 0, v_mctx_3483_);
v___x_3493_ = v___x_3490_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v_mctx_3483_);
lean_ctor_set(v_reuseFailAlloc_3495_, 1, v_cache_3485_);
lean_ctor_set(v_reuseFailAlloc_3495_, 2, v_zetaDeltaFVarIds_3486_);
lean_ctor_set(v_reuseFailAlloc_3495_, 3, v_postponed_3487_);
lean_ctor_set(v_reuseFailAlloc_3495_, 4, v_diag_3488_);
v___x_3493_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
lean_object* v___x_3494_; 
v___x_3494_ = lean_st_ref_put(v___y_3453_, v___x_3493_);
v_a_3474_ = v_fst_3482_;
goto v___jp_3473_;
}
}
}
v___jp_3498_:
{
lean_object* v_snd_3500_; lean_object* v_fst_3501_; lean_object* v_mctx_3502_; uint8_t v___x_3503_; 
v_snd_3500_ = lean_ctor_get(v___y_3499_, 1);
lean_inc(v_snd_3500_);
v_fst_3501_ = lean_ctor_get(v___y_3499_, 0);
lean_inc(v_fst_3501_);
lean_dec_ref(v___y_3499_);
v_mctx_3502_ = lean_ctor_get(v_snd_3500_, 1);
lean_inc_ref(v_mctx_3502_);
lean_dec(v_snd_3500_);
v___x_3503_ = lean_unbox(v_fst_3501_);
lean_dec(v_fst_3501_);
v_fst_3482_ = v___x_3503_;
v_mctx_3483_ = v_mctx_3502_;
goto v___jp_3481_;
}
}
else
{
uint8_t v_nondep_3511_; 
v_nondep_3511_ = lean_ctor_get_uint8(v_val_3472_, sizeof(void*)*5);
if (v_nondep_3511_ == 0)
{
lean_object* v_type_3512_; lean_object* v_value_3513_; lean_object* v___x_3514_; uint8_t v_fst_3516_; lean_object* v_snd_3517_; lean_object* v___y_3534_; lean_object* v_snd_3539_; lean_object* v___y_3545_; lean_object* v_mctx_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; uint8_t v___x_3554_; 
v_type_3512_ = lean_ctor_get(v_val_3472_, 3);
v_value_3513_ = lean_ctor_get(v_val_3472_, 4);
v___x_3514_ = lean_st_ref_get(v___y_3453_);
v_mctx_3551_ = lean_ctor_get(v___x_3514_, 0);
lean_inc_ref(v_mctx_3551_);
lean_dec(v___x_3514_);
v___x_3552_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3553_, 0, v___x_3552_);
lean_ctor_set(v___x_3553_, 1, v_mctx_3551_);
v___x_3554_ = l_Lean_Expr_hasFVar(v_type_3512_);
if (v___x_3554_ == 0)
{
uint8_t v___x_3555_; 
v___x_3555_ = l_Lean_Expr_hasMVar(v_type_3512_);
if (v___x_3555_ == 0)
{
v_snd_3539_ = v___x_3553_;
goto v___jp_3538_;
}
else
{
lean_object* v___x_3556_; 
lean_inc_ref(v_type_3512_);
lean_inc_ref(v___f_3478_);
v___x_3556_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3512_, v___x_3553_);
v___y_3545_ = v___x_3556_;
goto v___jp_3544_;
}
}
else
{
lean_object* v___x_3557_; 
lean_inc_ref(v_type_3512_);
lean_inc_ref(v___f_3478_);
v___x_3557_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3512_, v___x_3553_);
v___y_3545_ = v___x_3557_;
goto v___jp_3544_;
}
v___jp_3515_:
{
lean_object* v_mctx_3518_; lean_object* v___x_3519_; lean_object* v_cache_3520_; lean_object* v_zetaDeltaFVarIds_3521_; lean_object* v_postponed_3522_; lean_object* v_diag_3523_; lean_object* v___x_3525_; uint8_t v_isShared_3526_; uint8_t v_isSharedCheck_3531_; 
v_mctx_3518_ = lean_ctor_get(v_snd_3517_, 1);
lean_inc_ref(v_mctx_3518_);
lean_dec_ref(v_snd_3517_);
v___x_3519_ = lean_st_ref_take(v___y_3453_);
v_cache_3520_ = lean_ctor_get(v___x_3519_, 1);
v_zetaDeltaFVarIds_3521_ = lean_ctor_get(v___x_3519_, 2);
v_postponed_3522_ = lean_ctor_get(v___x_3519_, 3);
v_diag_3523_ = lean_ctor_get(v___x_3519_, 4);
v_isSharedCheck_3531_ = !lean_is_exclusive(v___x_3519_);
if (v_isSharedCheck_3531_ == 0)
{
lean_object* v_unused_3532_; 
v_unused_3532_ = lean_ctor_get(v___x_3519_, 0);
lean_dec(v_unused_3532_);
v___x_3525_ = v___x_3519_;
v_isShared_3526_ = v_isSharedCheck_3531_;
goto v_resetjp_3524_;
}
else
{
lean_inc(v_diag_3523_);
lean_inc(v_postponed_3522_);
lean_inc(v_zetaDeltaFVarIds_3521_);
lean_inc(v_cache_3520_);
lean_dec(v___x_3519_);
v___x_3525_ = lean_box(0);
v_isShared_3526_ = v_isSharedCheck_3531_;
goto v_resetjp_3524_;
}
v_resetjp_3524_:
{
lean_object* v___x_3528_; 
if (v_isShared_3526_ == 0)
{
lean_ctor_set(v___x_3525_, 0, v_mctx_3518_);
v___x_3528_ = v___x_3525_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v_mctx_3518_);
lean_ctor_set(v_reuseFailAlloc_3530_, 1, v_cache_3520_);
lean_ctor_set(v_reuseFailAlloc_3530_, 2, v_zetaDeltaFVarIds_3521_);
lean_ctor_set(v_reuseFailAlloc_3530_, 3, v_postponed_3522_);
lean_ctor_set(v_reuseFailAlloc_3530_, 4, v_diag_3523_);
v___x_3528_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
lean_object* v___x_3529_; 
v___x_3529_ = lean_st_ref_put(v___y_3453_, v___x_3528_);
v_a_3474_ = v_fst_3516_;
goto v___jp_3473_;
}
}
}
v___jp_3533_:
{
lean_object* v_fst_3535_; lean_object* v_snd_3536_; uint8_t v___x_3537_; 
v_fst_3535_ = lean_ctor_get(v___y_3534_, 0);
lean_inc(v_fst_3535_);
v_snd_3536_ = lean_ctor_get(v___y_3534_, 1);
lean_inc(v_snd_3536_);
lean_dec_ref(v___y_3534_);
v___x_3537_ = lean_unbox(v_fst_3535_);
lean_dec(v_fst_3535_);
v_fst_3516_ = v___x_3537_;
v_snd_3517_ = v_snd_3536_;
goto v___jp_3515_;
}
v___jp_3538_:
{
uint8_t v___x_3540_; 
v___x_3540_ = l_Lean_Expr_hasFVar(v_value_3513_);
if (v___x_3540_ == 0)
{
uint8_t v___x_3541_; 
v___x_3541_ = l_Lean_Expr_hasMVar(v_value_3513_);
if (v___x_3541_ == 0)
{
lean_dec_ref(v___f_3478_);
v_fst_3516_ = v___x_3541_;
v_snd_3517_ = v_snd_3539_;
goto v___jp_3515_;
}
else
{
lean_object* v___x_3542_; 
lean_inc_ref(v_value_3513_);
v___x_3542_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_value_3513_, v_snd_3539_);
v___y_3534_ = v___x_3542_;
goto v___jp_3533_;
}
}
else
{
lean_object* v___x_3543_; 
lean_inc_ref(v_value_3513_);
v___x_3543_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_value_3513_, v_snd_3539_);
v___y_3534_ = v___x_3543_;
goto v___jp_3533_;
}
}
v___jp_3544_:
{
lean_object* v_fst_3546_; uint8_t v___x_3547_; 
v_fst_3546_ = lean_ctor_get(v___y_3545_, 0);
v___x_3547_ = lean_unbox(v_fst_3546_);
if (v___x_3547_ == 0)
{
lean_object* v_snd_3548_; 
v_snd_3548_ = lean_ctor_get(v___y_3545_, 1);
lean_inc(v_snd_3548_);
lean_dec_ref(v___y_3545_);
v_snd_3539_ = v_snd_3548_;
goto v___jp_3538_;
}
else
{
lean_object* v_snd_3549_; uint8_t v___x_3550_; 
lean_inc(v_fst_3546_);
lean_dec_ref(v___f_3478_);
v_snd_3549_ = lean_ctor_get(v___y_3545_, 1);
lean_inc(v_snd_3549_);
lean_dec_ref(v___y_3545_);
v___x_3550_ = lean_unbox(v_fst_3546_);
lean_dec(v_fst_3546_);
v_fst_3516_ = v___x_3550_;
v_snd_3517_ = v_snd_3549_;
goto v___jp_3515_;
}
}
}
else
{
lean_object* v_type_3558_; lean_object* v___x_3559_; uint8_t v_fst_3561_; lean_object* v_mctx_3562_; lean_object* v___y_3578_; lean_object* v_mctx_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; uint8_t v___x_3586_; 
v_type_3558_ = lean_ctor_get(v_val_3472_, 3);
v___x_3559_ = lean_st_ref_get(v___y_3453_);
v_mctx_3583_ = lean_ctor_get(v___x_3559_, 0);
lean_inc_ref_n(v_mctx_3583_, 2);
lean_dec(v___x_3559_);
v___x_3584_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3585_, 0, v___x_3584_);
lean_ctor_set(v___x_3585_, 1, v_mctx_3583_);
v___x_3586_ = l_Lean_Expr_hasFVar(v_type_3558_);
if (v___x_3586_ == 0)
{
uint8_t v___x_3587_; 
v___x_3587_ = l_Lean_Expr_hasMVar(v_type_3558_);
if (v___x_3587_ == 0)
{
lean_dec_ref_known(v___x_3585_, 2);
lean_dec_ref(v___f_3478_);
v_fst_3561_ = v___x_3587_;
v_mctx_3562_ = v_mctx_3583_;
goto v___jp_3560_;
}
else
{
lean_object* v___x_3588_; 
lean_dec_ref(v_mctx_3583_);
lean_inc_ref(v_type_3558_);
v___x_3588_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3558_, v___x_3585_);
v___y_3578_ = v___x_3588_;
goto v___jp_3577_;
}
}
else
{
lean_object* v___x_3589_; 
lean_dec_ref(v_mctx_3583_);
lean_inc_ref(v_type_3558_);
v___x_3589_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3478_, v___f_3477_, v_type_3558_, v___x_3585_);
v___y_3578_ = v___x_3589_;
goto v___jp_3577_;
}
v___jp_3560_:
{
lean_object* v___x_3563_; lean_object* v_cache_3564_; lean_object* v_zetaDeltaFVarIds_3565_; lean_object* v_postponed_3566_; lean_object* v_diag_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3575_; 
v___x_3563_ = lean_st_ref_take(v___y_3453_);
v_cache_3564_ = lean_ctor_get(v___x_3563_, 1);
v_zetaDeltaFVarIds_3565_ = lean_ctor_get(v___x_3563_, 2);
v_postponed_3566_ = lean_ctor_get(v___x_3563_, 3);
v_diag_3567_ = lean_ctor_get(v___x_3563_, 4);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3575_ == 0)
{
lean_object* v_unused_3576_; 
v_unused_3576_ = lean_ctor_get(v___x_3563_, 0);
lean_dec(v_unused_3576_);
v___x_3569_ = v___x_3563_;
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_diag_3567_);
lean_inc(v_postponed_3566_);
lean_inc(v_zetaDeltaFVarIds_3565_);
lean_inc(v_cache_3564_);
lean_dec(v___x_3563_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v___x_3572_; 
if (v_isShared_3570_ == 0)
{
lean_ctor_set(v___x_3569_, 0, v_mctx_3562_);
v___x_3572_ = v___x_3569_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_mctx_3562_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v_cache_3564_);
lean_ctor_set(v_reuseFailAlloc_3574_, 2, v_zetaDeltaFVarIds_3565_);
lean_ctor_set(v_reuseFailAlloc_3574_, 3, v_postponed_3566_);
lean_ctor_set(v_reuseFailAlloc_3574_, 4, v_diag_3567_);
v___x_3572_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
lean_object* v___x_3573_; 
v___x_3573_ = lean_st_ref_put(v___y_3453_, v___x_3572_);
v_a_3474_ = v_fst_3561_;
goto v___jp_3473_;
}
}
}
v___jp_3577_:
{
lean_object* v_snd_3579_; lean_object* v_fst_3580_; lean_object* v_mctx_3581_; uint8_t v___x_3582_; 
v_snd_3579_ = lean_ctor_get(v___y_3578_, 1);
lean_inc(v_snd_3579_);
v_fst_3580_ = lean_ctor_get(v___y_3578_, 0);
lean_inc(v_fst_3580_);
lean_dec_ref(v___y_3578_);
v_mctx_3581_ = lean_ctor_get(v_snd_3579_, 1);
lean_inc_ref(v_mctx_3581_);
lean_dec(v_snd_3579_);
v___x_3582_ = lean_unbox(v_fst_3580_);
lean_dec(v_fst_3580_);
v_fst_3561_ = v___x_3582_;
v_mctx_3562_ = v_mctx_3581_;
goto v___jp_3560_;
}
}
}
v___jp_3473_:
{
if (v_a_3474_ == 0)
{
v_a_3463_ = v_snd_3457_;
goto v___jp_3462_;
}
else
{
lean_object* v___x_3475_; lean_object* v___x_3476_; 
v___x_3475_ = l_Lean_LocalDecl_fvarId(v_val_3472_);
v___x_3476_ = lean_array_push(v_snd_3457_, v___x_3475_);
v_a_3463_ = v___x_3476_;
goto v___jp_3462_;
}
}
}
else
{
v_a_3463_ = v_snd_3457_;
goto v___jp_3462_;
}
v___jp_3462_:
{
lean_object* v___x_3465_; 
if (v_isShared_3460_ == 0)
{
lean_ctor_set(v___x_3459_, 1, v_a_3463_);
lean_ctor_set(v___x_3459_, 0, v___x_3461_);
v___x_3465_ = v___x_3459_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v___x_3461_);
lean_ctor_set(v_reuseFailAlloc_3470_, 1, v_a_3463_);
v___x_3465_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
size_t v___x_3466_; size_t v___x_3467_; 
v___x_3466_ = ((size_t)1ULL);
v___x_3467_ = lean_usize_add(v_i_3451_, v___x_3466_);
v_i_3451_ = v___x_3467_;
v_b_3452_ = v___x_3465_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_as_3592_, lean_object* v_sz_3593_, lean_object* v_i_3594_, lean_object* v_b_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_){
_start:
{
size_t v_sz_boxed_3598_; size_t v_i_boxed_3599_; lean_object* v_res_3600_; 
v_sz_boxed_3598_ = lean_unbox_usize(v_sz_3593_);
lean_dec(v_sz_3593_);
v_i_boxed_3599_ = lean_unbox_usize(v_i_3594_);
lean_dec(v_i_3594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg(v_as_3592_, v_sz_boxed_3598_, v_i_boxed_3599_, v_b_3595_, v___y_3596_);
v_res_3600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3600_, 0, _res.v0);
}
lean_dec(v___y_3596_);
lean_dec_ref(v_as_3592_);
return v_res_3600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3(lean_object* v_as_3601_, size_t v_sz_3602_, size_t v_i_3603_, lean_object* v_b_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_){
_start:
{
uint8_t v___x_3610_; 
v___x_3610_ = lean_usize_dec_lt(v_i_3603_, v_sz_3602_);
if (v___x_3610_ == 0)
{
uint8_t v_tag_3611_; 
v_tag_3611_ = 0;
struct lean_results_1 _res = {v_b_3604_, v_tag_3611_};
return _res;
}
else
{
lean_object* v_snd_3612_; lean_object* v___x_3614_; uint8_t v_isShared_3615_; uint8_t v_isSharedCheck_3745_; 
v_snd_3612_ = lean_ctor_get(v_b_3604_, 1);
v_isSharedCheck_3745_ = !lean_is_exclusive(v_b_3604_);
if (v_isSharedCheck_3745_ == 0)
{
lean_object* v_unused_3746_; 
v_unused_3746_ = lean_ctor_get(v_b_3604_, 0);
lean_dec(v_unused_3746_);
v___x_3614_ = v_b_3604_;
v_isShared_3615_ = v_isSharedCheck_3745_;
goto v_resetjp_3613_;
}
else
{
lean_inc(v_snd_3612_);
lean_dec(v_b_3604_);
v___x_3614_ = lean_box(0);
v_isShared_3615_ = v_isSharedCheck_3745_;
goto v_resetjp_3613_;
}
v_resetjp_3613_:
{
lean_object* v___x_3616_; lean_object* v_a_3618_; lean_object* v_a_3626_; 
v___x_3616_ = lean_box(0);
v_a_3626_ = lean_array_uget_borrowed(v_as_3601_, v_i_3603_);
if (!lean_is_scalar(v_a_3626_))
{
lean_object* v_val_3627_; uint8_t v_a_3629_; lean_object* v___f_3632_; lean_object* v___f_3633_; 
v_val_3627_ = lean_ctor_get(v_a_3626_, 0);
v___f_3632_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__0));
lean_inc(v_snd_3612_);
v___f_3633_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3633_, 0, v_snd_3612_);
if (lean_obj_tag(v_val_3627_) == 0)
{
lean_object* v_type_3634_; lean_object* v___x_3635_; uint8_t v_fst_3637_; lean_object* v_mctx_3638_; lean_object* v___y_3654_; lean_object* v_mctx_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; uint8_t v___x_3662_; 
v_type_3634_ = lean_ctor_get(v_val_3627_, 3);
v___x_3635_ = lean_st_ref_get(v___y_3606_);
v_mctx_3659_ = lean_ctor_get(v___x_3635_, 0);
lean_inc_ref_n(v_mctx_3659_, 2);
lean_dec(v___x_3635_);
v___x_3660_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3661_, 0, v___x_3660_);
lean_ctor_set(v___x_3661_, 1, v_mctx_3659_);
v___x_3662_ = l_Lean_Expr_hasFVar(v_type_3634_);
if (v___x_3662_ == 0)
{
uint8_t v___x_3663_; 
v___x_3663_ = l_Lean_Expr_hasMVar(v_type_3634_);
if (v___x_3663_ == 0)
{
lean_dec_ref_known(v___x_3661_, 2);
lean_dec_ref(v___f_3633_);
v_fst_3637_ = v___x_3663_;
v_mctx_3638_ = v_mctx_3659_;
goto v___jp_3636_;
}
else
{
lean_object* v___x_3664_; 
lean_dec_ref(v_mctx_3659_);
lean_inc_ref(v_type_3634_);
v___x_3664_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3634_, v___x_3661_);
v___y_3654_ = v___x_3664_;
goto v___jp_3653_;
}
}
else
{
lean_object* v___x_3665_; 
lean_dec_ref(v_mctx_3659_);
lean_inc_ref(v_type_3634_);
v___x_3665_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3634_, v___x_3661_);
v___y_3654_ = v___x_3665_;
goto v___jp_3653_;
}
v___jp_3636_:
{
lean_object* v___x_3639_; lean_object* v_cache_3640_; lean_object* v_zetaDeltaFVarIds_3641_; lean_object* v_postponed_3642_; lean_object* v_diag_3643_; lean_object* v___x_3645_; uint8_t v_isShared_3646_; uint8_t v_isSharedCheck_3651_; 
v___x_3639_ = lean_st_ref_take(v___y_3606_);
v_cache_3640_ = lean_ctor_get(v___x_3639_, 1);
v_zetaDeltaFVarIds_3641_ = lean_ctor_get(v___x_3639_, 2);
v_postponed_3642_ = lean_ctor_get(v___x_3639_, 3);
v_diag_3643_ = lean_ctor_get(v___x_3639_, 4);
v_isSharedCheck_3651_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3651_ == 0)
{
lean_object* v_unused_3652_; 
v_unused_3652_ = lean_ctor_get(v___x_3639_, 0);
lean_dec(v_unused_3652_);
v___x_3645_ = v___x_3639_;
v_isShared_3646_ = v_isSharedCheck_3651_;
goto v_resetjp_3644_;
}
else
{
lean_inc(v_diag_3643_);
lean_inc(v_postponed_3642_);
lean_inc(v_zetaDeltaFVarIds_3641_);
lean_inc(v_cache_3640_);
lean_dec(v___x_3639_);
v___x_3645_ = lean_box(0);
v_isShared_3646_ = v_isSharedCheck_3651_;
goto v_resetjp_3644_;
}
v_resetjp_3644_:
{
lean_object* v___x_3648_; 
if (v_isShared_3646_ == 0)
{
lean_ctor_set(v___x_3645_, 0, v_mctx_3638_);
v___x_3648_ = v___x_3645_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v_mctx_3638_);
lean_ctor_set(v_reuseFailAlloc_3650_, 1, v_cache_3640_);
lean_ctor_set(v_reuseFailAlloc_3650_, 2, v_zetaDeltaFVarIds_3641_);
lean_ctor_set(v_reuseFailAlloc_3650_, 3, v_postponed_3642_);
lean_ctor_set(v_reuseFailAlloc_3650_, 4, v_diag_3643_);
v___x_3648_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
lean_object* v___x_3649_; 
v___x_3649_ = lean_st_ref_put(v___y_3606_, v___x_3648_);
v_a_3629_ = v_fst_3637_;
goto v___jp_3628_;
}
}
}
v___jp_3653_:
{
lean_object* v_snd_3655_; lean_object* v_fst_3656_; lean_object* v_mctx_3657_; uint8_t v___x_3658_; 
v_snd_3655_ = lean_ctor_get(v___y_3654_, 1);
lean_inc(v_snd_3655_);
v_fst_3656_ = lean_ctor_get(v___y_3654_, 0);
lean_inc(v_fst_3656_);
lean_dec_ref(v___y_3654_);
v_mctx_3657_ = lean_ctor_get(v_snd_3655_, 1);
lean_inc_ref(v_mctx_3657_);
lean_dec(v_snd_3655_);
v___x_3658_ = lean_unbox(v_fst_3656_);
lean_dec(v_fst_3656_);
v_fst_3637_ = v___x_3658_;
v_mctx_3638_ = v_mctx_3657_;
goto v___jp_3636_;
}
}
else
{
uint8_t v_nondep_3666_; 
v_nondep_3666_ = lean_ctor_get_uint8(v_val_3627_, sizeof(void*)*5);
if (v_nondep_3666_ == 0)
{
lean_object* v_type_3667_; lean_object* v_value_3668_; lean_object* v___x_3669_; uint8_t v_fst_3671_; lean_object* v_snd_3672_; lean_object* v___y_3689_; lean_object* v_snd_3694_; lean_object* v___y_3700_; lean_object* v_mctx_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; uint8_t v___x_3709_; 
v_type_3667_ = lean_ctor_get(v_val_3627_, 3);
v_value_3668_ = lean_ctor_get(v_val_3627_, 4);
v___x_3669_ = lean_st_ref_get(v___y_3606_);
v_mctx_3706_ = lean_ctor_get(v___x_3669_, 0);
lean_inc_ref(v_mctx_3706_);
lean_dec(v___x_3669_);
v___x_3707_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3707_);
lean_ctor_set(v___x_3708_, 1, v_mctx_3706_);
v___x_3709_ = l_Lean_Expr_hasFVar(v_type_3667_);
if (v___x_3709_ == 0)
{
uint8_t v___x_3710_; 
v___x_3710_ = l_Lean_Expr_hasMVar(v_type_3667_);
if (v___x_3710_ == 0)
{
v_snd_3694_ = v___x_3708_;
goto v___jp_3693_;
}
else
{
lean_object* v___x_3711_; 
lean_inc_ref(v_type_3667_);
lean_inc_ref(v___f_3633_);
v___x_3711_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3667_, v___x_3708_);
v___y_3700_ = v___x_3711_;
goto v___jp_3699_;
}
}
else
{
lean_object* v___x_3712_; 
lean_inc_ref(v_type_3667_);
lean_inc_ref(v___f_3633_);
v___x_3712_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3667_, v___x_3708_);
v___y_3700_ = v___x_3712_;
goto v___jp_3699_;
}
v___jp_3670_:
{
lean_object* v_mctx_3673_; lean_object* v___x_3674_; lean_object* v_cache_3675_; lean_object* v_zetaDeltaFVarIds_3676_; lean_object* v_postponed_3677_; lean_object* v_diag_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3686_; 
v_mctx_3673_ = lean_ctor_get(v_snd_3672_, 1);
lean_inc_ref(v_mctx_3673_);
lean_dec_ref(v_snd_3672_);
v___x_3674_ = lean_st_ref_take(v___y_3606_);
v_cache_3675_ = lean_ctor_get(v___x_3674_, 1);
v_zetaDeltaFVarIds_3676_ = lean_ctor_get(v___x_3674_, 2);
v_postponed_3677_ = lean_ctor_get(v___x_3674_, 3);
v_diag_3678_ = lean_ctor_get(v___x_3674_, 4);
v_isSharedCheck_3686_ = !lean_is_exclusive(v___x_3674_);
if (v_isSharedCheck_3686_ == 0)
{
lean_object* v_unused_3687_; 
v_unused_3687_ = lean_ctor_get(v___x_3674_, 0);
lean_dec(v_unused_3687_);
v___x_3680_ = v___x_3674_;
v_isShared_3681_ = v_isSharedCheck_3686_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_diag_3678_);
lean_inc(v_postponed_3677_);
lean_inc(v_zetaDeltaFVarIds_3676_);
lean_inc(v_cache_3675_);
lean_dec(v___x_3674_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3686_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
lean_ctor_set(v___x_3680_, 0, v_mctx_3673_);
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3685_; 
v_reuseFailAlloc_3685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3685_, 0, v_mctx_3673_);
lean_ctor_set(v_reuseFailAlloc_3685_, 1, v_cache_3675_);
lean_ctor_set(v_reuseFailAlloc_3685_, 2, v_zetaDeltaFVarIds_3676_);
lean_ctor_set(v_reuseFailAlloc_3685_, 3, v_postponed_3677_);
lean_ctor_set(v_reuseFailAlloc_3685_, 4, v_diag_3678_);
v___x_3683_ = v_reuseFailAlloc_3685_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
lean_object* v___x_3684_; 
v___x_3684_ = lean_st_ref_put(v___y_3606_, v___x_3683_);
v_a_3629_ = v_fst_3671_;
goto v___jp_3628_;
}
}
}
v___jp_3688_:
{
lean_object* v_fst_3690_; lean_object* v_snd_3691_; uint8_t v___x_3692_; 
v_fst_3690_ = lean_ctor_get(v___y_3689_, 0);
lean_inc(v_fst_3690_);
v_snd_3691_ = lean_ctor_get(v___y_3689_, 1);
lean_inc(v_snd_3691_);
lean_dec_ref(v___y_3689_);
v___x_3692_ = lean_unbox(v_fst_3690_);
lean_dec(v_fst_3690_);
v_fst_3671_ = v___x_3692_;
v_snd_3672_ = v_snd_3691_;
goto v___jp_3670_;
}
v___jp_3693_:
{
uint8_t v___x_3695_; 
v___x_3695_ = l_Lean_Expr_hasFVar(v_value_3668_);
if (v___x_3695_ == 0)
{
uint8_t v___x_3696_; 
v___x_3696_ = l_Lean_Expr_hasMVar(v_value_3668_);
if (v___x_3696_ == 0)
{
lean_dec_ref(v___f_3633_);
v_fst_3671_ = v___x_3696_;
v_snd_3672_ = v_snd_3694_;
goto v___jp_3670_;
}
else
{
lean_object* v___x_3697_; 
lean_inc_ref(v_value_3668_);
v___x_3697_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_value_3668_, v_snd_3694_);
v___y_3689_ = v___x_3697_;
goto v___jp_3688_;
}
}
else
{
lean_object* v___x_3698_; 
lean_inc_ref(v_value_3668_);
v___x_3698_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_value_3668_, v_snd_3694_);
v___y_3689_ = v___x_3698_;
goto v___jp_3688_;
}
}
v___jp_3699_:
{
lean_object* v_fst_3701_; uint8_t v___x_3702_; 
v_fst_3701_ = lean_ctor_get(v___y_3700_, 0);
v___x_3702_ = lean_unbox(v_fst_3701_);
if (v___x_3702_ == 0)
{
lean_object* v_snd_3703_; 
v_snd_3703_ = lean_ctor_get(v___y_3700_, 1);
lean_inc(v_snd_3703_);
lean_dec_ref(v___y_3700_);
v_snd_3694_ = v_snd_3703_;
goto v___jp_3693_;
}
else
{
lean_object* v_snd_3704_; uint8_t v___x_3705_; 
lean_inc(v_fst_3701_);
lean_dec_ref(v___f_3633_);
v_snd_3704_ = lean_ctor_get(v___y_3700_, 1);
lean_inc(v_snd_3704_);
lean_dec_ref(v___y_3700_);
v___x_3705_ = lean_unbox(v_fst_3701_);
lean_dec(v_fst_3701_);
v_fst_3671_ = v___x_3705_;
v_snd_3672_ = v_snd_3704_;
goto v___jp_3670_;
}
}
}
else
{
lean_object* v_type_3713_; lean_object* v___x_3714_; uint8_t v_fst_3716_; lean_object* v_mctx_3717_; lean_object* v___y_3733_; lean_object* v_mctx_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; uint8_t v___x_3741_; 
v_type_3713_ = lean_ctor_get(v_val_3627_, 3);
v___x_3714_ = lean_st_ref_get(v___y_3606_);
v_mctx_3738_ = lean_ctor_get(v___x_3714_, 0);
lean_inc_ref_n(v_mctx_3738_, 2);
lean_dec(v___x_3714_);
v___x_3739_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg___closed__2);
v___x_3740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3740_, 0, v___x_3739_);
lean_ctor_set(v___x_3740_, 1, v_mctx_3738_);
v___x_3741_ = l_Lean_Expr_hasFVar(v_type_3713_);
if (v___x_3741_ == 0)
{
uint8_t v___x_3742_; 
v___x_3742_ = l_Lean_Expr_hasMVar(v_type_3713_);
if (v___x_3742_ == 0)
{
lean_dec_ref_known(v___x_3740_, 2);
lean_dec_ref(v___f_3633_);
v_fst_3716_ = v___x_3742_;
v_mctx_3717_ = v_mctx_3738_;
goto v___jp_3715_;
}
else
{
lean_object* v___x_3743_; 
lean_dec_ref(v_mctx_3738_);
lean_inc_ref(v_type_3713_);
v___x_3743_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3713_, v___x_3740_);
v___y_3733_ = v___x_3743_;
goto v___jp_3732_;
}
}
else
{
lean_object* v___x_3744_; 
lean_dec_ref(v_mctx_3738_);
lean_inc_ref(v_type_3713_);
v___x_3744_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_3633_, v___f_3632_, v_type_3713_, v___x_3740_);
v___y_3733_ = v___x_3744_;
goto v___jp_3732_;
}
v___jp_3715_:
{
lean_object* v___x_3718_; lean_object* v_cache_3719_; lean_object* v_zetaDeltaFVarIds_3720_; lean_object* v_postponed_3721_; lean_object* v_diag_3722_; lean_object* v___x_3724_; uint8_t v_isShared_3725_; uint8_t v_isSharedCheck_3730_; 
v___x_3718_ = lean_st_ref_take(v___y_3606_);
v_cache_3719_ = lean_ctor_get(v___x_3718_, 1);
v_zetaDeltaFVarIds_3720_ = lean_ctor_get(v___x_3718_, 2);
v_postponed_3721_ = lean_ctor_get(v___x_3718_, 3);
v_diag_3722_ = lean_ctor_get(v___x_3718_, 4);
v_isSharedCheck_3730_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3730_ == 0)
{
lean_object* v_unused_3731_; 
v_unused_3731_ = lean_ctor_get(v___x_3718_, 0);
lean_dec(v_unused_3731_);
v___x_3724_ = v___x_3718_;
v_isShared_3725_ = v_isSharedCheck_3730_;
goto v_resetjp_3723_;
}
else
{
lean_inc(v_diag_3722_);
lean_inc(v_postponed_3721_);
lean_inc(v_zetaDeltaFVarIds_3720_);
lean_inc(v_cache_3719_);
lean_dec(v___x_3718_);
v___x_3724_ = lean_box(0);
v_isShared_3725_ = v_isSharedCheck_3730_;
goto v_resetjp_3723_;
}
v_resetjp_3723_:
{
lean_object* v___x_3727_; 
if (v_isShared_3725_ == 0)
{
lean_ctor_set(v___x_3724_, 0, v_mctx_3717_);
v___x_3727_ = v___x_3724_;
goto v_reusejp_3726_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v_mctx_3717_);
lean_ctor_set(v_reuseFailAlloc_3729_, 1, v_cache_3719_);
lean_ctor_set(v_reuseFailAlloc_3729_, 2, v_zetaDeltaFVarIds_3720_);
lean_ctor_set(v_reuseFailAlloc_3729_, 3, v_postponed_3721_);
lean_ctor_set(v_reuseFailAlloc_3729_, 4, v_diag_3722_);
v___x_3727_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3726_;
}
v_reusejp_3726_:
{
lean_object* v___x_3728_; 
v___x_3728_ = lean_st_ref_put(v___y_3606_, v___x_3727_);
v_a_3629_ = v_fst_3716_;
goto v___jp_3628_;
}
}
}
v___jp_3732_:
{
lean_object* v_snd_3734_; lean_object* v_fst_3735_; lean_object* v_mctx_3736_; uint8_t v___x_3737_; 
v_snd_3734_ = lean_ctor_get(v___y_3733_, 1);
lean_inc(v_snd_3734_);
v_fst_3735_ = lean_ctor_get(v___y_3733_, 0);
lean_inc(v_fst_3735_);
lean_dec_ref(v___y_3733_);
v_mctx_3736_ = lean_ctor_get(v_snd_3734_, 1);
lean_inc_ref(v_mctx_3736_);
lean_dec(v_snd_3734_);
v___x_3737_ = lean_unbox(v_fst_3735_);
lean_dec(v_fst_3735_);
v_fst_3716_ = v___x_3737_;
v_mctx_3717_ = v_mctx_3736_;
goto v___jp_3715_;
}
}
}
v___jp_3628_:
{
if (v_a_3629_ == 0)
{
v_a_3618_ = v_snd_3612_;
goto v___jp_3617_;
}
else
{
lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3630_ = l_Lean_LocalDecl_fvarId(v_val_3627_);
v___x_3631_ = lean_array_push(v_snd_3612_, v___x_3630_);
v_a_3618_ = v___x_3631_;
goto v___jp_3617_;
}
}
}
else
{
v_a_3618_ = v_snd_3612_;
goto v___jp_3617_;
}
v___jp_3617_:
{
lean_object* v___x_3620_; 
if (v_isShared_3615_ == 0)
{
lean_ctor_set(v___x_3614_, 1, v_a_3618_);
lean_ctor_set(v___x_3614_, 0, v___x_3616_);
v___x_3620_ = v___x_3614_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3625_; 
v_reuseFailAlloc_3625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3625_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3625_, 1, v_a_3618_);
v___x_3620_ = v_reuseFailAlloc_3625_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
size_t v___x_3621_; size_t v___x_3622_; 
v___x_3621_ = ((size_t)1ULL);
v___x_3622_ = lean_usize_add(v_i_3603_, v___x_3621_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg(v_as_3601_, v_sz_3602_, v___x_3622_, v___x_3620_, v___y_3606_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3___boxed(lean_object* v_as_3747_, lean_object* v_sz_3748_, lean_object* v_i_3749_, lean_object* v_b_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_){
_start:
{
size_t v_sz_boxed_3756_; size_t v_i_boxed_3757_; lean_object* v_res_3758_; 
v_sz_boxed_3756_ = lean_unbox_usize(v_sz_3748_);
lean_dec(v_sz_3748_);
v_i_boxed_3757_ = lean_unbox_usize(v_i_3749_);
lean_dec(v_i_3749_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3(v_as_3747_, v_sz_boxed_3756_, v_i_boxed_3757_, v_b_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_);
v_res_3758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3758_, 0, _res.v0);
}
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec_ref(v_as_3747_);
return v_res_3758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1(lean_object* v_t_3759_, lean_object* v_init_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
lean_object* v_root_3766_; lean_object* v_tail_3767_; lean_object* v___y_3768_; uint8_t v___y_3769_; 
v_root_3766_ = lean_ctor_get(v_t_3759_, 0);
v_tail_3767_ = lean_ctor_get(v_t_3759_, 1);
lean_inc_ref(v_init_3760_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2(v_init_3760_, v_root_3766_, v_init_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_);
v___y_3768_ = _res.v0;
v___y_3769_ = _res.v1;
}
lean_dec_ref(v_init_3760_);
if (v___y_3769_ == 0)
{
if (lean_obj_tag(v___y_3768_) == 0)
{
lean_object* v_a_3770_; uint8_t v_tag_3771_; 
v_a_3770_ = lean_ctor_get(v___y_3768_, 0);
lean_inc(v_a_3770_);
lean_dec_ref_known(v___y_3768_, 1);
v_tag_3771_ = 0;
struct lean_results_1 _res = {v_a_3770_, v_tag_3771_};
return _res;
}
else
{
lean_object* v_a_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; size_t v_sz_3775_; size_t v___x_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v_a_3772_ = lean_ctor_get(v___y_3768_, 0);
lean_inc(v_a_3772_);
lean_dec_ref_known(v___y_3768_, 1);
v___x_3773_ = lean_box(0);
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3773_);
lean_ctor_set(v___x_3774_, 1, v_a_3772_);
v_sz_3775_ = lean_array_size(v_tail_3767_);
v___x_3776_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3(v_tail_3767_, v_sz_3775_, v___x_3776_, v___x_3774_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
lean_object* v_fst_3779_; 
v_fst_3779_ = lean_ctor_get(v___y_3777_, 0);
if (!lean_is_scalar(v_fst_3779_))
{
lean_object* v_val_3782_; uint8_t v_tag_3783_; 
lean_inc_ref(v_fst_3779_);
lean_dec(v___y_3777_);
v_val_3782_ = lean_ctor_get(v_fst_3779_, 0);
lean_inc(v_val_3782_);
lean_dec_ref_known(v_fst_3779_, 1);
v_tag_3783_ = 0;
struct lean_results_1 _res = {v_val_3782_, v_tag_3783_};
return _res;
}
else
{
lean_object* v_snd_3780_; uint8_t v_tag_3781_; 
v_snd_3780_ = lean_ctor_get(v___y_3777_, 1);
lean_inc(v_snd_3780_);
lean_dec(v___y_3777_);
v_tag_3781_ = 0;
struct lean_results_1 _res = {v_snd_3780_, v_tag_3781_};
return _res;
}
}
else
{
uint8_t v_tag_3784_; 
v_tag_3784_ = 1;
struct lean_results_1 _res = {v___y_3777_, v_tag_3784_};
return _res;
}
}
}
else
{
uint8_t v_tag_3785_; 
v_tag_3785_ = 1;
struct lean_results_1 _res = {v___y_3768_, v_tag_3785_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1___boxed(lean_object* v_t_3786_, lean_object* v_init_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_){
_start:
{
lean_object* v_res_3793_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1(v_t_3786_, v_init_3787_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v_res_3793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3793_, 0, _res.v0);
}
lean_dec(v___y_3791_);
lean_dec_ref(v___y_3790_);
lean_dec(v___y_3789_);
lean_dec_ref(v___y_3788_);
lean_dec_ref(v_t_3786_);
return v_res_3793_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27(lean_object* v_goal_3794_, lean_object* v_fvarIds_3795_, lean_object* v_a_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_, lean_object* v_a_3799_){
_start:
{
lean_object* v___y_3801_; uint8_t v___y_3802_; 
lean_inc(v_goal_3794_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_goal_3794_, v_a_3796_, v_a_3797_, v_a_3798_, v_a_3799_);
v___y_3801_ = _res.v0;
v___y_3802_ = _res.v1;
}
if (v___y_3802_ == 0)
{
lean_object* v_lctx_3803_; lean_object* v_decls_3804_; lean_object* v___y_3805_; uint8_t v___y_3806_; 
v_lctx_3803_ = lean_ctor_get(v___y_3801_, 1);
lean_inc_ref(v_lctx_3803_);
lean_dec(v___y_3801_);
v_decls_3804_ = lean_ctor_get(v_lctx_3803_, 1);
lean_inc_ref(v_decls_3804_);
lean_dec_ref(v_lctx_3803_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1(v_decls_3804_, v_fvarIds_3795_, v_a_3796_, v_a_3797_, v_a_3798_, v_a_3799_);
v___y_3805_ = _res.v0;
v___y_3806_ = _res.v1;
}
lean_dec_ref(v_decls_3804_);
if (v___y_3806_ == 0)
{
lean_object* v___y_3807_; uint8_t v___y_3808_; 
{
struct lean_results_1 _res = l_Lean_MVarId_tryClearMany(v_goal_3794_, v___y_3805_, v_a_3796_, v_a_3797_, v_a_3798_, v_a_3799_);
v___y_3807_ = _res.v0;
v___y_3808_ = _res.v1;
}
lean_dec(v___y_3805_);
struct lean_results_1 _res = {v___y_3807_, v___y_3808_};
return _res;
}
else
{
uint8_t v_tag_3809_; 
lean_dec(v_goal_3794_);
v_tag_3809_ = 1;
struct lean_results_1 _res = {v___y_3805_, v_tag_3809_};
return _res;
}
}
else
{
uint8_t v_tag_3810_; 
lean_dec_ref(v_fvarIds_3795_);
lean_dec(v_goal_3794_);
v_tag_3810_ = 1;
struct lean_results_1 _res = {v___y_3801_, v_tag_3810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27___boxed(lean_object* v_goal_3811_, lean_object* v_fvarIds_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_){
_start:
{
lean_object* v_res_3818_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27(v_goal_3811_, v_fvarIds_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v_res_3818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3818_, 0, _res.v0);
}
lean_dec(v_a_3816_);
lean_dec_ref(v_a_3815_);
lean_dec(v_a_3814_);
lean_dec_ref(v_a_3813_);
return v_res_3818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6(lean_object* v_as_3819_, size_t v_sz_3820_, size_t v_i_3821_, lean_object* v_b_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___redArg(v_as_3819_, v_sz_3820_, v_i_3821_, v_b_3822_, v___y_3824_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6___boxed(lean_object* v_as_3830_, lean_object* v_sz_3831_, lean_object* v_i_3832_, lean_object* v_b_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_){
_start:
{
size_t v_sz_boxed_3839_; size_t v_i_boxed_3840_; lean_object* v_res_3841_; 
v_sz_boxed_3839_ = lean_unbox_usize(v_sz_3831_);
lean_dec(v_sz_3831_);
v_i_boxed_3840_ = lean_unbox_usize(v_i_3832_);
lean_dec(v_i_3832_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__3_spec__6(v_as_3830_, v_sz_boxed_3839_, v_i_boxed_3840_, v_b_3833_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_);
v_res_3841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3841_, 0, _res.v0);
}
lean_dec(v___y_3837_);
lean_dec_ref(v___y_3836_);
lean_dec(v___y_3835_);
lean_dec_ref(v___y_3834_);
lean_dec_ref(v_as_3830_);
return v_res_3841_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5(lean_object* v_as_3842_, size_t v_sz_3843_, size_t v_i_3844_, lean_object* v_b_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___redArg(v_as_3842_, v_sz_3843_, v_i_3844_, v_b_3845_, v___y_3847_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5___boxed(lean_object* v_as_3853_, lean_object* v_sz_3854_, lean_object* v_i_3855_, lean_object* v_b_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_){
_start:
{
size_t v_sz_boxed_3862_; size_t v_i_boxed_3863_; lean_object* v_res_3864_; 
v_sz_boxed_3862_ = lean_unbox_usize(v_sz_3854_);
lean_dec(v_sz_3854_);
v_i_boxed_3863_ = lean_unbox_usize(v_i_3855_);
lean_dec(v_i_3855_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27_spec__1_spec__2_spec__4_spec__5(v_as_3853_, v_sz_boxed_3862_, v_i_boxed_3863_, v_b_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
v_res_3864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3864_, 0, _res.v0);
}
lean_dec(v___y_3860_);
lean_dec_ref(v___y_3859_);
lean_dec(v___y_3858_);
lean_dec_ref(v___y_3857_);
lean_dec_ref(v_as_3853_);
return v_res_3864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1(lean_object* v_fs_3865_, lean_object* v_as_3866_, size_t v_sz_3867_, size_t v_i_3868_, lean_object* v_b_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_){
_start:
{
uint8_t v___x_3877_; 
v___x_3877_ = lean_usize_dec_lt(v_i_3868_, v_sz_3867_);
if (v___x_3877_ == 0)
{
uint8_t v_tag_3878_; 
v_tag_3878_ = 0;
struct lean_results_1 _res = {v_b_3869_, v_tag_3878_};
return _res;
}
else
{
lean_object* v_a_3879_; lean_object* v_fst_3880_; lean_object* v_snd_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___y_3884_; uint8_t v___y_3885_; 
v_a_3879_ = lean_array_uget_borrowed(v_as_3866_, v_i_3868_);
v_fst_3880_ = lean_ctor_get(v_a_3879_, 0);
v_snd_3881_ = lean_ctor_get(v_a_3879_, 1);
v___x_3882_ = lean_box(0);
lean_inc(v_snd_3881_);
v___x_3883_ = l_Lean_Meta_FVarSubst_get(v_fs_3865_, v_snd_3881_);
lean_inc(v_fst_3880_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_fst_3880_, v___x_3883_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_, v___y_3875_);
v___y_3884_ = _res.v0;
v___y_3885_ = _res.v1;
}
if (v___y_3885_ == 0)
{
size_t v___x_3886_; size_t v___x_3887_; 
lean_dec(v___y_3884_);
v___x_3886_ = ((size_t)1ULL);
v___x_3887_ = lean_usize_add(v_i_3868_, v___x_3886_);
v_i_3868_ = v___x_3887_;
v_b_3869_ = v___x_3882_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3884_, v___y_3885_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1___boxed(lean_object* v_fs_3890_, lean_object* v_as_3891_, lean_object* v_sz_3892_, lean_object* v_i_3893_, lean_object* v_b_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_){
_start:
{
size_t v_sz_boxed_3902_; size_t v_i_boxed_3903_; lean_object* v_res_3904_; 
v_sz_boxed_3902_ = lean_unbox_usize(v_sz_3892_);
lean_dec(v_sz_3892_);
v_i_boxed_3903_ = lean_unbox_usize(v_i_3893_);
lean_dec(v_i_3893_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1(v_fs_3890_, v_as_3891_, v_sz_boxed_3902_, v_i_boxed_3903_, v_b_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_);
v_res_3904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3904_, 0, _res.v0);
}
lean_dec(v___y_3900_);
lean_dec_ref(v___y_3899_);
lean_dec(v___y_3898_);
lean_dec_ref(v___y_3897_);
lean_dec(v___y_3896_);
lean_dec_ref(v___y_3895_);
lean_dec_ref(v_as_3891_);
lean_dec(v_fs_3890_);
return v_res_3904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0(lean_object* v_fs_3905_, lean_object* v_toTag_3906_, size_t v_sz_3907_, size_t v___x_3908_, lean_object* v___x_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_){
_start:
{
lean_object* v___y_3917_; uint8_t v___y_3918_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__1(v_fs_3905_, v_toTag_3906_, v_sz_3907_, v___x_3908_, v___x_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_);
v___y_3917_ = _res.v0;
v___y_3918_ = _res.v1;
}
if (v___y_3918_ == 0)
{
uint8_t v_tag_3919_; 
lean_dec(v___y_3917_);
v_tag_3919_ = 0;
struct lean_results_1 _res = {v___x_3909_, v_tag_3919_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3917_, v___y_3918_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0___boxed(lean_object* v_fs_3920_, lean_object* v_toTag_3921_, lean_object* v_sz_3922_, lean_object* v___x_3923_, lean_object* v___x_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
size_t v_sz_boxed_3932_; size_t v___x_1138__boxed_3933_; lean_object* v_res_3934_; 
v_sz_boxed_3932_ = lean_unbox_usize(v_sz_3922_);
lean_dec(v_sz_3922_);
v___x_1138__boxed_3933_ = lean_unbox_usize(v___x_3923_);
lean_dec(v___x_3923_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0(v_fs_3920_, v_toTag_3921_, v_sz_boxed_3932_, v___x_1138__boxed_3933_, v___x_3924_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
v_res_3934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3934_, 0, _res.v0);
}
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec(v___y_3926_);
lean_dec_ref(v___y_3925_);
lean_dec_ref(v_toTag_3921_);
lean_dec(v_fs_3920_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3(lean_object* v_as_3935_, size_t v_i_3936_, size_t v_stop_3937_, lean_object* v_b_3938_){
_start:
{
lean_object* v___y_3940_; uint8_t v___x_3944_; 
v___x_3944_ = lean_usize_dec_eq(v_i_3936_, v_stop_3937_);
if (v___x_3944_ == 0)
{
lean_object* v___x_3945_; uint8_t v___x_3946_; 
v___x_3945_ = lean_array_uget_borrowed(v_as_3935_, v_i_3936_);
v___x_3946_ = l_Lean_Expr_isFVar(v___x_3945_);
if (v___x_3946_ == 0)
{
v___y_3940_ = v_b_3938_;
goto v___jp_3939_;
}
else
{
lean_object* v___x_3947_; 
lean_inc(v___x_3945_);
v___x_3947_ = lean_array_push(v_b_3938_, v___x_3945_);
v___y_3940_ = v___x_3947_;
goto v___jp_3939_;
}
}
else
{
return v_b_3938_;
}
v___jp_3939_:
{
size_t v___x_3941_; size_t v___x_3942_; 
v___x_3941_ = ((size_t)1ULL);
v___x_3942_ = lean_usize_add(v_i_3936_, v___x_3941_);
v_i_3936_ = v___x_3942_;
v_b_3938_ = v___y_3940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3___boxed(lean_object* v_as_3948_, lean_object* v_i_3949_, lean_object* v_stop_3950_, lean_object* v_b_3951_){
_start:
{
size_t v_i_boxed_3952_; size_t v_stop_boxed_3953_; lean_object* v_res_3954_; 
v_i_boxed_3952_ = lean_unbox_usize(v_i_3949_);
lean_dec(v_i_3949_);
v_stop_boxed_3953_ = lean_unbox_usize(v_stop_3950_);
lean_dec(v_stop_3950_);
v_res_3954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3(v_as_3948_, v_i_boxed_3952_, v_stop_boxed_3953_, v_b_3951_);
lean_dec_ref(v_as_3948_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2(lean_object* v_fs_3955_, size_t v_sz_3956_, size_t v_i_3957_, lean_object* v_bs_3958_){
_start:
{
uint8_t v___x_3959_; 
v___x_3959_ = lean_usize_dec_lt(v_i_3957_, v_sz_3956_);
if (v___x_3959_ == 0)
{
return v_bs_3958_;
}
else
{
lean_object* v_v_3960_; lean_object* v___x_3961_; lean_object* v_bs_x27_3962_; lean_object* v___x_3963_; size_t v___x_3964_; size_t v___x_3965_; lean_object* v___x_3966_; 
v_v_3960_ = lean_array_uget(v_bs_3958_, v_i_3957_);
v___x_3961_ = lean_unsigned_to_nat(0u);
v_bs_x27_3962_ = lean_array_uset(v_bs_3958_, v_i_3957_, v___x_3961_);
v___x_3963_ = l_Lean_Meta_FVarSubst_get(v_fs_3955_, v_v_3960_);
v___x_3964_ = ((size_t)1ULL);
v___x_3965_ = lean_usize_add(v_i_3957_, v___x_3964_);
v___x_3966_ = lean_array_uset(v_bs_x27_3962_, v_i_3957_, v___x_3963_);
v_i_3957_ = v___x_3965_;
v_bs_3958_ = v___x_3966_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2___boxed(lean_object* v_fs_3968_, lean_object* v_sz_3969_, lean_object* v_i_3970_, lean_object* v_bs_3971_){
_start:
{
size_t v_sz_boxed_3972_; size_t v_i_boxed_3973_; lean_object* v_res_3974_; 
v_sz_boxed_3972_ = lean_unbox_usize(v_sz_3969_);
lean_dec(v_sz_3969_);
v_i_boxed_3973_ = lean_unbox_usize(v_i_3970_);
lean_dec(v_i_3970_);
v_res_3974_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2(v_fs_3968_, v_sz_boxed_3972_, v_i_boxed_3973_, v_bs_3971_);
lean_dec(v_fs_3968_);
return v_res_3974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0(size_t v_sz_3975_, size_t v_i_3976_, lean_object* v_bs_3977_){
_start:
{
uint8_t v___x_3978_; 
v___x_3978_ = lean_usize_dec_lt(v_i_3976_, v_sz_3975_);
if (v___x_3978_ == 0)
{
return v_bs_3977_;
}
else
{
lean_object* v_v_3979_; lean_object* v___x_3980_; lean_object* v_bs_x27_3981_; lean_object* v___x_3982_; size_t v___x_3983_; size_t v___x_3984_; lean_object* v___x_3985_; 
v_v_3979_ = lean_array_uget(v_bs_3977_, v_i_3976_);
v___x_3980_ = lean_unsigned_to_nat(0u);
v_bs_x27_3981_ = lean_array_uset(v_bs_3977_, v_i_3976_, v___x_3980_);
v___x_3982_ = l_Lean_Expr_fvarId_x21(v_v_3979_);
lean_dec(v_v_3979_);
v___x_3983_ = ((size_t)1ULL);
v___x_3984_ = lean_usize_add(v_i_3976_, v___x_3983_);
v___x_3985_ = lean_array_uset(v_bs_x27_3981_, v_i_3976_, v___x_3982_);
v_i_3976_ = v___x_3984_;
v_bs_3977_ = v___x_3985_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0___boxed(lean_object* v_sz_3987_, lean_object* v_i_3988_, lean_object* v_bs_3989_){
_start:
{
size_t v_sz_boxed_3990_; size_t v_i_boxed_3991_; lean_object* v_res_3992_; 
v_sz_boxed_3990_ = lean_unbox_usize(v_sz_3987_);
lean_dec(v_sz_3987_);
v_i_boxed_3991_ = lean_unbox_usize(v_i_3988_);
lean_dec(v_i_3988_);
v_res_3992_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0(v_sz_boxed_3990_, v_i_boxed_3991_, v_bs_3989_);
return v_res_3992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish(lean_object* v_toTag_3997_, lean_object* v_g_3998_, lean_object* v_fs_3999_, lean_object* v_clears_4000_, lean_object* v_gs_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_){
_start:
{
lean_object* v___y_4010_; size_t v_sz_4027_; size_t v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; uint8_t v___x_4033_; 
v_sz_4027_ = lean_array_size(v_clears_4000_);
v___x_4028_ = ((size_t)0ULL);
v___x_4029_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__2(v_fs_3999_, v_sz_4027_, v___x_4028_, v_clears_4000_);
v___x_4030_ = lean_unsigned_to_nat(0u);
v___x_4031_ = lean_array_get_size(v___x_4029_);
v___x_4032_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___closed__0));
v___x_4033_ = lean_nat_dec_lt(v___x_4030_, v___x_4031_);
if (v___x_4033_ == 0)
{
lean_dec_ref(v___x_4029_);
v___y_4010_ = v___x_4032_;
goto v___jp_4009_;
}
else
{
size_t v___x_4034_; lean_object* v___x_4035_; 
v___x_4034_ = lean_usize_of_nat(v___x_4031_);
v___x_4035_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__3(v___x_4029_, v___x_4028_, v___x_4034_, v___x_4032_);
lean_dec_ref(v___x_4029_);
v___y_4010_ = v___x_4035_;
goto v___jp_4009_;
}
v___jp_4009_:
{
size_t v_sz_4011_; size_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___y_4014_; uint8_t v___y_4015_; 
v_sz_4011_ = lean_array_size(v___y_4010_);
v___x_4012_ = ((size_t)0ULL);
v___x_4013_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish_spec__0(v_sz_4011_, v___x_4012_, v___y_4010_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_tryClearMany_x27(v_g_3998_, v___x_4013_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_);
v___y_4014_ = _res.v0;
v___y_4015_ = _res.v1;
}
if (v___y_4015_ == 0)
{
lean_object* v___x_4016_; size_t v_sz_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___f_4020_; lean_object* v___y_4021_; uint8_t v___y_4022_; 
v___x_4016_ = lean_box(0);
v_sz_4017_ = lean_array_size(v_toTag_3997_);
v___x_4018_ = lean_box_usize(v_sz_4017_);
v___x_4019_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed__const__1));
v___f_4020_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4020_, 0, v_fs_3999_);
lean_closure_set(v___f_4020_, 1, v_toTag_3997_);
lean_closure_set(v___f_4020_, 2, v___x_4018_);
lean_closure_set(v___f_4020_, 3, v___x_4019_);
lean_closure_set(v___f_4020_, 4, v___x_4016_);
lean_inc(v___y_4014_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v___y_4014_, v___f_4020_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_);
v___y_4021_ = _res.v0;
v___y_4022_ = _res.v1;
}
if (v___y_4022_ == 0)
{
lean_object* v___x_4023_; uint8_t v_tag_4024_; 
lean_dec(v___y_4021_);
v___x_4023_ = lean_array_push(v_gs_4001_, v___y_4014_);
v_tag_4024_ = 0;
struct lean_results_1 _res = {v___x_4023_, v_tag_4024_};
return _res;
}
else
{
uint8_t v_tag_4025_; 
lean_dec(v___y_4014_);
lean_dec_ref(v_gs_4001_);
v_tag_4025_ = 1;
struct lean_results_1 _res = {v___y_4021_, v_tag_4025_};
return _res;
}
}
else
{
uint8_t v_tag_4026_; 
lean_dec_ref(v_gs_4001_);
lean_dec(v_fs_3999_);
lean_dec_ref(v_toTag_3997_);
v_tag_4026_ = 1;
struct lean_results_1 _res = {v___y_4014_, v_tag_4026_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed(lean_object* v_toTag_4036_, lean_object* v_g_4037_, lean_object* v_fs_4038_, lean_object* v_clears_4039_, lean_object* v_gs_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_){
_start:
{
lean_object* v_res_4048_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish(v_toTag_4036_, v_g_4037_, v_fs_4038_, v_clears_4039_, v_gs_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
v_res_4048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4048_, 0, _res.v0);
}
lean_dec(v_a_4046_);
lean_dec_ref(v_a_4045_);
lean_dec(v_a_4044_);
lean_dec_ref(v_a_4043_);
lean_dec(v_a_4042_);
lean_dec_ref(v_a_4041_);
return v_res_4048_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; 
v___x_4049_ = lean_box(0);
v___x_4050_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_4051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4051_, 0, v___x_4050_);
lean_ctor_set(v___x_4051_, 1, v___x_4049_);
return v___x_4051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg(){
_start:
{
lean_object* v___x_4053_; uint8_t v_tag_4054_; 
v___x_4053_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0);
v_tag_4054_ = 1;
struct lean_results_1 _res = {v___x_4053_, v_tag_4054_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___boxed(lean_object* v___y_4055_){
_start:
{
lean_object* v_res_4056_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
v_res_4056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4056_, 0, _res.v0);
}
return v_res_4056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0(lean_object* v_00_u03b1_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___boxed(lean_object* v_00_u03b1_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
lean_object* v_res_4071_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0(v_00_u03b1_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v_res_4071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4071_, 0, _res.v0);
}
lean_dec(v___y_4069_);
lean_dec_ref(v___y_4068_);
lean_dec(v___y_4067_);
lean_dec_ref(v___y_4066_);
return v_res_4071_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(lean_object* v_stx_4110_, lean_object* v_a_4111_, lean_object* v_a_4112_, lean_object* v_a_4113_, lean_object* v_a_4114_){
_start:
{
lean_object* v___x_4116_; uint8_t v___x_4117_; 
v___x_4116_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1));
lean_inc(v_stx_4110_);
v___x_4117_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4116_);
if (v___x_4117_ == 0)
{
lean_object* v___x_4118_; uint8_t v___x_4119_; 
v___x_4118_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1));
lean_inc(v_stx_4110_);
v___x_4119_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4118_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; uint8_t v___x_4121_; 
v___x_4120_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__1));
lean_inc(v_stx_4110_);
v___x_4121_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4120_);
if (v___x_4121_ == 0)
{
lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4122_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__4));
lean_inc(v_stx_4110_);
v___x_4123_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4124_; uint8_t v___x_4125_; 
v___x_4124_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__3));
lean_inc(v_stx_4110_);
v___x_4125_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4124_);
if (v___x_4125_ == 0)
{
lean_object* v___x_4126_; uint8_t v___x_4127_; 
v___x_4126_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__5));
lean_inc(v_stx_4110_);
v___x_4127_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4126_);
if (v___x_4127_ == 0)
{
lean_object* v___x_4128_; uint8_t v___x_4129_; 
v___x_4128_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__7));
lean_inc(v_stx_4110_);
v___x_4129_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_4130_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9));
lean_inc(v_stx_4110_);
v___x_4131_ = l_Lean_Syntax_isOfKind(v_stx_4110_, v___x_4130_);
if (v___x_4131_ == 0)
{
lean_dec(v_stx_4110_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
}
else
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___y_4136_; uint8_t v___y_4137_; 
v___x_4134_ = lean_unsigned_to_nat(1u);
v___x_4135_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4134_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v___x_4135_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_);
v___y_4136_ = _res.v0;
v___y_4137_ = _res.v1;
}
if (v___y_4137_ == 0)
{
lean_object* v___x_4138_; uint8_t v_tag_4139_; 
v___x_4138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4138_, 0, v_stx_4110_);
lean_ctor_set(v___x_4138_, 1, v___y_4136_);
v_tag_4139_ = 0;
struct lean_results_1 _res = {v___x_4138_, v_tag_4139_};
return _res;
}
else
{
lean_dec(v_stx_4110_);
struct lean_results_1 _res = {v___y_4136_, v___y_4137_};
return _res;
}
}
}
else
{
lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v_ps_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___y_4146_; uint8_t v___y_4147_; 
v___x_4140_ = lean_unsigned_to_nat(1u);
v___x_4141_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4140_);
v_ps_4142_ = l_Lean_Syntax_getArgs(v___x_4141_);
lean_dec(v___x_4141_);
v___x_4143_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_ps_4142_);
lean_dec_ref(v_ps_4142_);
v___x_4144_ = lean_array_to_list(v___x_4143_);
v___x_4145_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1(v___x_4144_, v___x_4145_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_);
v___y_4146_ = _res.v0;
v___y_4147_ = _res.v1;
}
if (v___y_4147_ == 0)
{
lean_object* v___x_4148_; uint8_t v_tag_4149_; 
v___x_4148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4148_, 0, v_stx_4110_);
lean_ctor_set(v___x_4148_, 1, v___y_4146_);
v_tag_4149_ = 0;
struct lean_results_1 _res = {v___x_4148_, v_tag_4149_};
return _res;
}
else
{
uint8_t v_tag_4150_; 
lean_dec(v_stx_4110_);
v_tag_4150_ = 1;
struct lean_results_1 _res = {v___y_4146_, v_tag_4150_};
return _res;
}
}
}
else
{
lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___y_4153_; uint8_t v___y_4154_; 
v___x_4151_ = lean_unsigned_to_nat(1u);
v___x_4152_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4151_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v___x_4152_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_);
v___y_4153_ = _res.v0;
v___y_4154_ = _res.v1;
}
if (v___y_4154_ == 0)
{
lean_object* v___x_4155_; uint8_t v_tag_4156_; 
v___x_4155_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4155_, 0, v_stx_4110_);
lean_ctor_set(v___x_4155_, 1, v___y_4153_);
v_tag_4156_ = 0;
struct lean_results_1 _res = {v___x_4155_, v_tag_4156_};
return _res;
}
else
{
lean_dec(v_stx_4110_);
struct lean_results_1 _res = {v___y_4153_, v___y_4154_};
return _res;
}
}
}
else
{
lean_object* v___x_4157_; uint8_t v_tag_4158_; 
v___x_4157_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4157_, 0, v_stx_4110_);
v_tag_4158_ = 0;
struct lean_results_1 _res = {v___x_4157_, v_tag_4158_};
return _res;
}
}
else
{
lean_object* v___x_4159_; lean_object* v_h_4160_; lean_object* v___x_4161_; uint8_t v___x_4162_; 
v___x_4159_ = lean_unsigned_to_nat(0u);
v_h_4160_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4159_);
lean_dec(v_stx_4110_);
v___x_4161_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__11));
lean_inc(v_h_4160_);
v___x_4162_ = l_Lean_Syntax_isOfKind(v_h_4160_, v___x_4161_);
if (v___x_4162_ == 0)
{
lean_dec(v_h_4160_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
}
else
{
lean_object* v___x_4165_; lean_object* v___x_4166_; uint8_t v_tag_4167_; 
v___x_4165_ = l_Lean_TSyntax_getId(v_h_4160_);
v___x_4166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4166_, 0, v_h_4160_);
lean_ctor_set(v___x_4166_, 1, v___x_4165_);
v_tag_4167_ = 0;
struct lean_results_1 _res = {v___x_4166_, v_tag_4167_};
return _res;
}
}
}
else
{
lean_object* v___x_4168_; lean_object* v___x_4169_; uint8_t v_tag_4170_; 
v___x_4168_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
v___x_4169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4169_, 0, v_stx_4110_);
lean_ctor_set(v___x_4169_, 1, v___x_4168_);
v_tag_4170_ = 0;
struct lean_results_1 _res = {v___x_4169_, v_tag_4170_};
return _res;
}
}
else
{
lean_object* v___x_4171_; lean_object* v___x_4172_; uint8_t v___x_4173_; 
v___x_4171_ = lean_unsigned_to_nat(0u);
v___x_4172_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4171_);
lean_inc(v___x_4172_);
v___x_4173_ = l_Lean_Syntax_isOfKind(v___x_4172_, v___x_4116_);
if (v___x_4173_ == 0)
{
lean_dec(v___x_4172_);
lean_dec(v_stx_4110_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
}
else
{
lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; uint8_t v___x_4179_; 
v___x_4176_ = lean_unsigned_to_nat(1u);
v___x_4177_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4176_);
v___x_4178_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_4177_);
v___x_4179_ = l_Lean_Syntax_matchesNull(v___x_4177_, v___x_4178_);
if (v___x_4179_ == 0)
{
uint8_t v___x_4180_; 
lean_dec(v_stx_4110_);
v___x_4180_ = l_Lean_Syntax_matchesNull(v___x_4177_, v___x_4171_);
if (v___x_4180_ == 0)
{
lean_dec(v___x_4172_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg();
}
else
{
v_stx_4110_ = v___x_4172_;
goto _start;
}
}
else
{
lean_object* v_t_4185_; lean_object* v___y_4186_; uint8_t v___y_4187_; 
v_t_4185_ = l_Lean_Syntax_getArg(v___x_4177_, v___x_4176_);
lean_dec(v___x_4177_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v___x_4172_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_);
v___y_4186_ = _res.v0;
v___y_4187_ = _res.v1;
}
if (v___y_4187_ == 0)
{
lean_object* v___x_4188_; uint8_t v_tag_4189_; 
v___x_4188_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v___x_4188_, 0, v_stx_4110_);
lean_ctor_set(v___x_4188_, 1, v___y_4186_);
lean_ctor_set(v___x_4188_, 2, v_t_4185_);
v_tag_4189_ = 0;
struct lean_results_1 _res = {v___x_4188_, v_tag_4189_};
return _res;
}
else
{
lean_dec(v_t_4185_);
lean_dec(v_stx_4110_);
struct lean_results_1 _res = {v___y_4186_, v___y_4187_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v_ps_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___y_4196_; uint8_t v___y_4197_; 
v___x_4190_ = lean_unsigned_to_nat(0u);
v___x_4191_ = l_Lean_Syntax_getArg(v_stx_4110_, v___x_4190_);
v_ps_4192_ = l_Lean_Syntax_getArgs(v___x_4191_);
lean_dec(v___x_4191_);
v___x_4193_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_ps_4192_);
lean_dec_ref(v_ps_4192_);
v___x_4194_ = lean_array_to_list(v___x_4193_);
v___x_4195_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1(v___x_4194_, v___x_4195_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_);
v___y_4196_ = _res.v0;
v___y_4197_ = _res.v1;
}
if (v___y_4197_ == 0)
{
lean_object* v___x_4198_; uint8_t v_tag_4199_; 
v___x_4198_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_alts_x27(v_stx_4110_, v___y_4196_);
v_tag_4199_ = 0;
struct lean_results_1 _res = {v___x_4198_, v_tag_4199_};
return _res;
}
else
{
uint8_t v_tag_4200_; 
lean_dec(v_stx_4110_);
v_tag_4200_ = 1;
struct lean_results_1 _res = {v___y_4196_, v_tag_4200_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1(lean_object* v_x_4201_, lean_object* v_x_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
if (!lean_is_scalar(v_x_4201_))
{
lean_object* v_head_4210_; lean_object* v_tail_4211_; lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4223_; 
v_head_4210_ = lean_ctor_get(v_x_4201_, 0);
v_tail_4211_ = lean_ctor_get(v_x_4201_, 1);
v_isSharedCheck_4223_ = !lean_is_exclusive(v_x_4201_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4213_ = v_x_4201_;
v_isShared_4214_ = v_isSharedCheck_4223_;
goto v_resetjp_4212_;
}
else
{
lean_inc(v_tail_4211_);
lean_inc(v_head_4210_);
lean_dec(v_x_4201_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4223_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___y_4215_; uint8_t v___y_4216_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v_head_4210_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
v___y_4215_ = _res.v0;
v___y_4216_ = _res.v1;
}
if (v___y_4216_ == 0)
{
lean_object* v___x_4218_; 
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 1, v_x_4202_);
lean_ctor_set(v___x_4213_, 0, v___y_4215_);
v___x_4218_ = v___x_4213_;
goto v_reusejp_4217_;
}
else
{
lean_object* v_reuseFailAlloc_4221_; 
v_reuseFailAlloc_4221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4221_, 0, v___y_4215_);
lean_ctor_set(v_reuseFailAlloc_4221_, 1, v_x_4202_);
v___x_4218_ = v_reuseFailAlloc_4221_;
goto v_reusejp_4217_;
}
v_reusejp_4217_:
{
v_x_4201_ = v_tail_4211_;
v_x_4202_ = v___x_4218_;
goto _start;
}
}
else
{
uint8_t v_tag_4222_; 
lean_del_object(v___x_4213_);
lean_dec(v_tail_4211_);
lean_dec(v_x_4202_);
v_tag_4222_ = 1;
struct lean_results_1 _res = {v___y_4215_, v_tag_4222_};
return _res;
}
}
}
else
{
lean_object* v___x_4208_; uint8_t v_tag_4209_; 
v___x_4208_ = l_List_reverse___redArg(v_x_4202_);
v_tag_4209_ = 0;
struct lean_results_1 _res = {v___x_4208_, v_tag_4209_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1___boxed(lean_object* v_x_4224_, lean_object* v_x_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_){
_start:
{
lean_object* v_res_4231_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__1(v_x_4224_, v_x_4225_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_);
v_res_4231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4231_, 0, _res.v0);
}
lean_dec(v___y_4229_);
lean_dec_ref(v___y_4228_);
lean_dec(v___y_4227_);
lean_dec_ref(v___y_4226_);
return v_res_4231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___boxed(lean_object* v_stx_4232_, lean_object* v_a_4233_, lean_object* v_a_4234_, lean_object* v_a_4235_, lean_object* v_a_4236_, lean_object* v_a_4237_){
_start:
{
lean_object* v_res_4238_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v_stx_4232_, v_a_4233_, v_a_4234_, v_a_4235_, v_a_4236_);
v_res_4238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4238_, 0, _res.v0);
}
lean_dec(v_a_4236_);
lean_dec_ref(v_a_4235_);
lean_dec(v_a_4234_);
lean_dec_ref(v_a_4233_);
return v_res_4238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg(lean_object* v_fst_4239_, lean_object* v_as_4240_, size_t v_sz_4241_, size_t v_i_4242_, lean_object* v_b_4243_){
_start:
{
lean_object* v_a_4246_; uint8_t v___x_4251_; 
v___x_4251_ = lean_usize_dec_lt(v_i_4242_, v_sz_4241_);
if (v___x_4251_ == 0)
{
uint8_t v_tag_4252_; 
v_tag_4252_ = 0;
struct lean_results_1 _res = {v_b_4243_, v_tag_4252_};
return _res;
}
else
{
lean_object* v_fst_4253_; lean_object* v_snd_4254_; lean_object* v___x_4256_; uint8_t v_isShared_4257_; uint8_t v_isSharedCheck_4274_; 
v_fst_4253_ = lean_ctor_get(v_b_4243_, 0);
v_snd_4254_ = lean_ctor_get(v_b_4243_, 1);
v_isSharedCheck_4274_ = !lean_is_exclusive(v_b_4243_);
if (v_isSharedCheck_4274_ == 0)
{
v___x_4256_ = v_b_4243_;
v_isShared_4257_ = v_isSharedCheck_4274_;
goto v_resetjp_4255_;
}
else
{
lean_inc(v_snd_4254_);
lean_inc(v_fst_4253_);
lean_dec(v_b_4243_);
v___x_4256_ = lean_box(0);
v_isShared_4257_ = v_isSharedCheck_4274_;
goto v_resetjp_4255_;
}
v_resetjp_4255_:
{
lean_object* v_a_4258_; lean_object* v_expr_4259_; lean_object* v_hName_x3f_4260_; lean_object* v___x_4261_; uint8_t v___x_4271_; 
v_a_4258_ = lean_array_uget_borrowed(v_as_4240_, v_i_4242_);
v_expr_4259_ = lean_ctor_get(v_a_4258_, 0);
v_hName_x3f_4260_ = lean_ctor_get(v_a_4258_, 2);
v___x_4261_ = lean_box(0);
v___x_4271_ = l_Lean_Expr_isFVar(v_expr_4259_);
if (v___x_4271_ == 0)
{
goto v___jp_4262_;
}
else
{
if (!lean_is_scalar(v_hName_x3f_4260_))
{
goto v___jp_4262_;
}
else
{
lean_object* v___x_4272_; lean_object* v___x_4273_; 
lean_del_object(v___x_4256_);
lean_inc_ref(v_expr_4259_);
v___x_4272_ = lean_array_push(v_fst_4253_, v_expr_4259_);
v___x_4273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4273_, 0, v___x_4272_);
lean_ctor_set(v___x_4273_, 1, v_snd_4254_);
v_a_4246_ = v___x_4273_;
goto v___jp_4245_;
}
}
v___jp_4262_:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4269_; 
v___x_4263_ = lean_array_get_borrowed(v___x_4261_, v_fst_4239_, v_snd_4254_);
lean_inc(v___x_4263_);
v___x_4264_ = l_Lean_mkFVar(v___x_4263_);
v___x_4265_ = lean_array_push(v_fst_4253_, v___x_4264_);
v___x_4266_ = lean_unsigned_to_nat(1u);
v___x_4267_ = lean_nat_add(v_snd_4254_, v___x_4266_);
lean_dec(v_snd_4254_);
if (v_isShared_4257_ == 0)
{
lean_ctor_set(v___x_4256_, 1, v___x_4267_);
lean_ctor_set(v___x_4256_, 0, v___x_4265_);
v___x_4269_ = v___x_4256_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v___x_4265_);
lean_ctor_set(v_reuseFailAlloc_4270_, 1, v___x_4267_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
v_a_4246_ = v___x_4269_;
goto v___jp_4245_;
}
}
}
}
v___jp_4245_:
{
size_t v___x_4247_; size_t v___x_4248_; 
v___x_4247_ = ((size_t)1ULL);
v___x_4248_ = lean_usize_add(v_i_4242_, v___x_4247_);
v_i_4242_ = v___x_4248_;
v_b_4243_ = v_a_4246_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg___boxed(lean_object* v_fst_4275_, lean_object* v_as_4276_, lean_object* v_sz_4277_, lean_object* v_i_4278_, lean_object* v_b_4279_, lean_object* v___y_4280_){
_start:
{
size_t v_sz_boxed_4281_; size_t v_i_boxed_4282_; lean_object* v_res_4283_; 
v_sz_boxed_4281_ = lean_unbox_usize(v_sz_4277_);
lean_dec(v_sz_4277_);
v_i_boxed_4282_ = lean_unbox_usize(v_i_4278_);
lean_dec(v_i_4278_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg(v_fst_4275_, v_as_4276_, v_sz_boxed_4281_, v_i_boxed_4282_, v_b_4279_);
v_res_4283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4283_, 0, _res.v0);
}
lean_dec_ref(v_as_4276_);
lean_dec_ref(v_fst_4275_);
return v_res_4283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1(lean_object* v_as_4284_, size_t v_i_4285_, size_t v_stop_4286_, lean_object* v_b_4287_){
_start:
{
lean_object* v___y_4289_; uint8_t v___x_4293_; 
v___x_4293_ = lean_usize_dec_eq(v_i_4285_, v_stop_4286_);
if (v___x_4293_ == 0)
{
lean_object* v___x_4294_; lean_object* v_expr_4295_; lean_object* v_hName_x3f_4296_; uint8_t v___x_4297_; 
v___x_4294_ = lean_array_uget_borrowed(v_as_4284_, v_i_4285_);
v_expr_4295_ = lean_ctor_get(v___x_4294_, 0);
v_hName_x3f_4296_ = lean_ctor_get(v___x_4294_, 2);
v___x_4297_ = l_Lean_Expr_isFVar(v_expr_4295_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4298_; 
lean_inc(v___x_4294_);
v___x_4298_ = lean_array_push(v_b_4287_, v___x_4294_);
v___y_4289_ = v___x_4298_;
goto v___jp_4288_;
}
else
{
if (!lean_is_scalar(v_hName_x3f_4296_))
{
lean_object* v___x_4299_; 
lean_inc(v___x_4294_);
v___x_4299_ = lean_array_push(v_b_4287_, v___x_4294_);
v___y_4289_ = v___x_4299_;
goto v___jp_4288_;
}
else
{
v___y_4289_ = v_b_4287_;
goto v___jp_4288_;
}
}
}
else
{
return v_b_4287_;
}
v___jp_4288_:
{
size_t v___x_4290_; size_t v___x_4291_; 
v___x_4290_ = ((size_t)1ULL);
v___x_4291_ = lean_usize_add(v_i_4285_, v___x_4290_);
v_i_4285_ = v___x_4291_;
v_b_4287_ = v___y_4289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1___boxed(lean_object* v_as_4300_, lean_object* v_i_4301_, lean_object* v_stop_4302_, lean_object* v_b_4303_){
_start:
{
size_t v_i_boxed_4304_; size_t v_stop_boxed_4305_; lean_object* v_res_4306_; 
v_i_boxed_4304_ = lean_unbox_usize(v_i_4301_);
lean_dec(v_i_4301_);
v_stop_boxed_4305_ = lean_unbox_usize(v_stop_4302_);
lean_dec(v_stop_4302_);
v_res_4306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1(v_as_4300_, v_i_boxed_4304_, v_stop_boxed_4305_, v_b_4303_);
lean_dec_ref(v_as_4300_);
return v_res_4306_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar(lean_object* v_goal_4312_, lean_object* v_args_4313_, lean_object* v_a_4314_, lean_object* v_a_4315_, lean_object* v_a_4316_, lean_object* v_a_4317_){
_start:
{
lean_object* v___y_4320_; lean_object* v___y_4321_; lean_object* v___y_4322_; lean_object* v_lower_4323_; lean_object* v_upper_4324_; lean_object* v_j_4330_; lean_object* v___y_4332_; lean_object* v___x_4349_; lean_object* v___x_4350_; uint8_t v___x_4351_; 
v_j_4330_ = lean_unsigned_to_nat(0u);
v___x_4349_ = lean_array_get_size(v_args_4313_);
v___x_4350_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__1));
v___x_4351_ = lean_nat_dec_lt(v_j_4330_, v___x_4349_);
if (v___x_4351_ == 0)
{
v___y_4332_ = v___x_4350_;
goto v___jp_4331_;
}
else
{
size_t v___x_4352_; size_t v___x_4353_; lean_object* v___x_4354_; 
v___x_4352_ = ((size_t)0ULL);
v___x_4353_ = lean_usize_of_nat(v___x_4349_);
v___x_4354_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__1(v_args_4313_, v___x_4352_, v___x_4353_, v___x_4350_);
v___y_4332_ = v___x_4354_;
goto v___jp_4331_;
}
v___jp_4319_:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; uint8_t v_tag_4329_; 
v___x_4325_ = l_Array_toSubarray___redArg(v___y_4321_, v_lower_4323_, v_upper_4324_);
v___x_4326_ = l_Subarray_copy___redArg(v___x_4325_);
v___x_4327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4327_, 0, v___x_4326_);
lean_ctor_set(v___x_4327_, 1, v___y_4320_);
v___x_4328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4328_, 0, v___y_4322_);
lean_ctor_set(v___x_4328_, 1, v___x_4327_);
v_tag_4329_ = 0;
struct lean_results_1 _res = {v___x_4328_, v_tag_4329_};
return _res;
}
v___jp_4331_:
{
uint8_t v___x_4333_; lean_object* v___y_4334_; uint8_t v___y_4335_; 
v___x_4333_ = 3;
{
struct lean_results_1 _res = l_Lean_MVarId_generalize(v_goal_4312_, v___y_4332_, v___x_4333_, v_a_4314_, v_a_4315_, v_a_4316_, v_a_4317_);
v___y_4334_ = _res.v0;
v___y_4335_ = _res.v1;
}
if (v___y_4335_ == 0)
{
lean_object* v_fst_4336_; lean_object* v_snd_4337_; lean_object* v___x_4338_; size_t v_sz_4339_; size_t v___x_4340_; lean_object* v___y_4341_; uint8_t v___y_4342_; 
v_fst_4336_ = lean_ctor_get(v___y_4334_, 0);
lean_inc(v_fst_4336_);
v_snd_4337_ = lean_ctor_get(v___y_4334_, 1);
lean_inc(v_snd_4337_);
lean_dec(v___y_4334_);
v___x_4338_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___closed__0));
v_sz_4339_ = lean_array_size(v_args_4313_);
v___x_4340_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg(v_fst_4336_, v_args_4313_, v_sz_4339_, v___x_4340_, v___x_4338_);
v___y_4341_ = _res.v0;
v___y_4342_ = _res.v1;
}
if (v___y_4342_ == 0)
{
lean_object* v_fst_4343_; lean_object* v_snd_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; 
v_fst_4343_ = lean_ctor_get(v___y_4341_, 0);
lean_inc(v_fst_4343_);
v_snd_4344_ = lean_ctor_get(v___y_4341_, 1);
lean_inc(v_snd_4344_);
lean_dec(v___y_4341_);
v___x_4345_ = lean_array_get_size(v_fst_4336_);
v___x_4346_ = lean_nat_dec_le(v_snd_4344_, v_j_4330_);
if (v___x_4346_ == 0)
{
v___y_4320_ = v_snd_4337_;
v___y_4321_ = v_fst_4336_;
v___y_4322_ = v_fst_4343_;
v_lower_4323_ = v_snd_4344_;
v_upper_4324_ = v___x_4345_;
goto v___jp_4319_;
}
else
{
lean_dec(v_snd_4344_);
v___y_4320_ = v_snd_4337_;
v___y_4321_ = v_fst_4336_;
v___y_4322_ = v_fst_4343_;
v_lower_4323_ = v_j_4330_;
v_upper_4324_ = v___x_4345_;
goto v___jp_4319_;
}
}
else
{
uint8_t v_tag_4347_; 
lean_dec(v_snd_4337_);
lean_dec(v_fst_4336_);
v_tag_4347_ = 1;
struct lean_results_1 _res = {v___y_4341_, v_tag_4347_};
return _res;
}
}
else
{
uint8_t v_tag_4348_; 
v_tag_4348_ = 1;
struct lean_results_1 _res = {v___y_4334_, v_tag_4348_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar___boxed(lean_object* v_goal_4355_, lean_object* v_args_4356_, lean_object* v_a_4357_, lean_object* v_a_4358_, lean_object* v_a_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_){
_start:
{
lean_object* v_res_4362_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar(v_goal_4355_, v_args_4356_, v_a_4357_, v_a_4358_, v_a_4359_, v_a_4360_);
v_res_4362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4362_, 0, _res.v0);
}
lean_dec(v_a_4360_);
lean_dec_ref(v_a_4359_);
lean_dec(v_a_4358_);
lean_dec_ref(v_a_4357_);
lean_dec_ref(v_args_4356_);
return v_res_4362_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0(lean_object* v_fst_4363_, lean_object* v_as_4364_, size_t v_sz_4365_, size_t v_i_4366_, lean_object* v_b_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___redArg(v_fst_4363_, v_as_4364_, v_sz_4365_, v_i_4366_, v_b_4367_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0___boxed(lean_object* v_fst_4375_, lean_object* v_as_4376_, lean_object* v_sz_4377_, lean_object* v_i_4378_, lean_object* v_b_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_){
_start:
{
size_t v_sz_boxed_4385_; size_t v_i_boxed_4386_; lean_object* v_res_4387_; 
v_sz_boxed_4385_ = lean_unbox_usize(v_sz_4377_);
lean_dec(v_sz_4377_);
v_i_boxed_4386_ = lean_unbox_usize(v_i_4378_);
lean_dec(v_i_4378_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar_spec__0(v_fst_4375_, v_as_4376_, v_sz_boxed_4385_, v_i_boxed_4386_, v_b_4379_, v___y_4380_, v___y_4381_, v___y_4382_, v___y_4383_);
v_res_4387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4387_, 0, _res.v0);
}
lean_dec(v___y_4383_);
lean_dec_ref(v___y_4382_);
lean_dec(v___y_4381_);
lean_dec_ref(v___y_4380_);
lean_dec_ref(v_as_4376_);
lean_dec_ref(v_fst_4375_);
return v_res_4387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1(lean_object* v_as_4388_, size_t v_i_4389_, size_t v_stop_4390_, lean_object* v_b_4391_){
_start:
{
lean_object* v___y_4393_; uint8_t v___x_4397_; 
v___x_4397_ = lean_usize_dec_eq(v_i_4389_, v_stop_4390_);
if (v___x_4397_ == 0)
{
lean_object* v___x_4398_; lean_object* v_fst_4399_; 
v___x_4398_ = lean_array_uget_borrowed(v_as_4388_, v_i_4389_);
v_fst_4399_ = lean_ctor_get(v___x_4398_, 0);
if (!lean_is_scalar(v_fst_4399_))
{
lean_object* v_val_4400_; lean_object* v___x_4401_; 
v_val_4400_ = lean_ctor_get(v_fst_4399_, 0);
lean_inc(v_val_4400_);
v___x_4401_ = lean_array_push(v_b_4391_, v_val_4400_);
v___y_4393_ = v___x_4401_;
goto v___jp_4392_;
}
else
{
v___y_4393_ = v_b_4391_;
goto v___jp_4392_;
}
}
else
{
return v_b_4391_;
}
v___jp_4392_:
{
size_t v___x_4394_; size_t v___x_4395_; 
v___x_4394_ = ((size_t)1ULL);
v___x_4395_ = lean_usize_add(v_i_4389_, v___x_4394_);
v_i_4389_ = v___x_4395_;
v_b_4391_ = v___y_4393_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1___boxed(lean_object* v_as_4402_, lean_object* v_i_4403_, lean_object* v_stop_4404_, lean_object* v_b_4405_){
_start:
{
size_t v_i_boxed_4406_; size_t v_stop_boxed_4407_; lean_object* v_res_4408_; 
v_i_boxed_4406_ = lean_unbox_usize(v_i_4403_);
lean_dec(v_i_4403_);
v_stop_boxed_4407_ = lean_unbox_usize(v_stop_4404_);
lean_dec(v_stop_4404_);
v_res_4408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1(v_as_4402_, v_i_boxed_4406_, v_stop_boxed_4407_, v_b_4405_);
lean_dec_ref(v_as_4402_);
return v_res_4408_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1(lean_object* v_as_4411_, lean_object* v_start_4412_, lean_object* v_stop_4413_){
_start:
{
lean_object* v___x_4414_; uint8_t v___x_4415_; 
v___x_4414_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___closed__0));
v___x_4415_ = lean_nat_dec_lt(v_start_4412_, v_stop_4413_);
if (v___x_4415_ == 0)
{
return v___x_4414_;
}
else
{
lean_object* v___x_4416_; uint8_t v___x_4417_; 
v___x_4416_ = lean_array_get_size(v_as_4411_);
v___x_4417_ = lean_nat_dec_le(v_stop_4413_, v___x_4416_);
if (v___x_4417_ == 0)
{
uint8_t v___x_4418_; 
v___x_4418_ = lean_nat_dec_lt(v_start_4412_, v___x_4416_);
if (v___x_4418_ == 0)
{
return v___x_4414_;
}
else
{
size_t v___x_4419_; size_t v___x_4420_; lean_object* v___x_4421_; 
v___x_4419_ = lean_usize_of_nat(v_start_4412_);
v___x_4420_ = lean_usize_of_nat(v___x_4416_);
v___x_4421_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1(v_as_4411_, v___x_4419_, v___x_4420_, v___x_4414_);
return v___x_4421_;
}
}
else
{
size_t v___x_4422_; size_t v___x_4423_; lean_object* v___x_4424_; 
v___x_4422_ = lean_usize_of_nat(v_start_4412_);
v___x_4423_ = lean_usize_of_nat(v_stop_4413_);
v___x_4424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1_spec__1(v_as_4411_, v___x_4422_, v___x_4423_, v___x_4414_);
return v___x_4424_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1___boxed(lean_object* v_as_4425_, lean_object* v_start_4426_, lean_object* v_stop_4427_){
_start:
{
lean_object* v_res_4428_; 
v_res_4428_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1(v_as_4425_, v_start_4426_, v_stop_4427_);
lean_dec(v_stop_4427_);
lean_dec(v_start_4426_);
lean_dec_ref(v_as_4425_);
return v_res_4428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0(lean_object* v_as_4429_, lean_object* v_bs_4430_, lean_object* v_i_4431_, lean_object* v_cs_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
lean_object* v___y_4441_; lean_object* v___y_4442_; lean_object* v___y_4443_; lean_object* v___y_4444_; lean_object* v___x_4452_; uint8_t v___x_4453_; 
v___x_4452_ = lean_array_get_size(v_as_4429_);
v___x_4453_ = lean_nat_dec_lt(v_i_4431_, v___x_4452_);
if (v___x_4453_ == 0)
{
uint8_t v_tag_4454_; 
lean_dec(v_i_4431_);
v_tag_4454_ = 0;
struct lean_results_1 _res = {v_cs_4432_, v_tag_4454_};
return _res;
}
else
{
lean_object* v___x_4455_; uint8_t v___x_4456_; 
v___x_4455_ = lean_array_get_size(v_bs_4430_);
v___x_4456_ = lean_nat_dec_lt(v_i_4431_, v___x_4455_);
if (v___x_4456_ == 0)
{
uint8_t v_tag_4457_; 
lean_dec(v_i_4431_);
v_tag_4457_ = 0;
struct lean_results_1 _res = {v_cs_4432_, v_tag_4457_};
return _res;
}
else
{
lean_object* v_a_4458_; lean_object* v_fst_4459_; lean_object* v_snd_4460_; lean_object* v_fst_4462_; lean_object* v_snd_4463_; lean_object* v___y_4464_; lean_object* v___y_4465_; lean_object* v___y_4466_; lean_object* v___y_4467_; lean_object* v___y_4468_; lean_object* v___y_4469_; lean_object* v_b_4487_; 
v_a_4458_ = lean_array_fget_borrowed(v_as_4429_, v_i_4431_);
v_fst_4459_ = lean_ctor_get(v_a_4458_, 0);
lean_inc(v_fst_4459_);
v_snd_4460_ = lean_ctor_get(v_a_4458_, 1);
v_b_4487_ = lean_array_fget(v_bs_4430_, v_i_4431_);
if (lean_obj_tag(v_b_4487_) == 4)
{
lean_object* v_ref_4488_; lean_object* v_a_4489_; lean_object* v_a_4490_; lean_object* v___x_4492_; uint8_t v_isShared_4493_; uint8_t v_isSharedCheck_4513_; 
v_ref_4488_ = lean_ctor_get(v_b_4487_, 0);
v_a_4489_ = lean_ctor_get(v_b_4487_, 1);
v_a_4490_ = lean_ctor_get(v_b_4487_, 2);
v_isSharedCheck_4513_ = !lean_is_exclusive(v_b_4487_);
if (v_isSharedCheck_4513_ == 0)
{
v___x_4492_ = v_b_4487_;
v_isShared_4493_ = v_isSharedCheck_4513_;
goto v_resetjp_4491_;
}
else
{
lean_inc(v_a_4490_);
lean_inc(v_a_4489_);
lean_inc(v_ref_4488_);
lean_dec(v_b_4487_);
v___x_4492_ = lean_box(0);
v_isShared_4493_ = v_isSharedCheck_4513_;
goto v_resetjp_4491_;
}
v_resetjp_4491_:
{
lean_object* v_toCold_4494_; lean_object* v_currRecDepth_4495_; lean_object* v_ref_4496_; uint16_t v_optionFlags_4497_; uint8_t v_suppressElabErrors_4498_; uint8_t v_checkDeprecated_4499_; uint8_t v_isRecordingDeps_4500_; lean_object* v_ref_4501_; lean_object* v___x_4502_; lean_object* v___y_4503_; uint8_t v___y_4504_; 
v_toCold_4494_ = lean_ctor_get(v___y_4437_, 0);
v_currRecDepth_4495_ = lean_ctor_get(v___y_4437_, 1);
v_ref_4496_ = lean_ctor_get(v___y_4437_, 2);
v_optionFlags_4497_ = lean_ctor_get_uint16(v___y_4437_, sizeof(void*)*3);
v_suppressElabErrors_4498_ = lean_ctor_get_uint8(v___y_4437_, sizeof(void*)*3 + 2);
v_checkDeprecated_4499_ = lean_ctor_get_uint8(v___y_4437_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4500_ = lean_ctor_get_uint8(v___y_4437_, sizeof(void*)*3 + 4);
v_ref_4501_ = l_Lean_replaceRef(v_ref_4488_, v_ref_4496_);
lean_inc(v_currRecDepth_4495_);
lean_inc_ref(v_toCold_4494_);
v___x_4502_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4502_, 0, v_toCold_4494_);
lean_ctor_set(v___x_4502_, 1, v_currRecDepth_4495_);
lean_ctor_set(v___x_4502_, 2, v_ref_4501_);
lean_ctor_set_uint16(v___x_4502_, sizeof(void*)*3, v_optionFlags_4497_);
lean_ctor_set_uint8(v___x_4502_, sizeof(void*)*3 + 2, v_suppressElabErrors_4498_);
lean_ctor_set_uint8(v___x_4502_, sizeof(void*)*3 + 3, v_checkDeprecated_4499_);
lean_ctor_set_uint8(v___x_4502_, sizeof(void*)*3 + 4, v_isRecordingDeps_4500_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v_a_4490_, v___y_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___x_4502_, v___y_4438_);
v___y_4503_ = _res.v0;
v___y_4504_ = _res.v1;
}
if (v___y_4504_ == 0)
{
lean_object* v___y_4505_; uint8_t v___y_4506_; 
lean_inc(v___y_4503_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v___y_4503_, v___y_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___x_4502_, v___y_4438_);
v___y_4505_ = _res.v0;
v___y_4506_ = _res.v1;
}
lean_dec_ref_known(v___x_4502_, 3);
if (v___y_4506_ == 0)
{
lean_object* v___x_4508_; 
if (v_isShared_4493_ == 0)
{
lean_ctor_set(v___x_4492_, 2, v___y_4505_);
v___x_4508_ = v___x_4492_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4510_; 
v_reuseFailAlloc_4510_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4510_, 0, v_ref_4488_);
lean_ctor_set(v_reuseFailAlloc_4510_, 1, v_a_4489_);
lean_ctor_set(v_reuseFailAlloc_4510_, 2, v___y_4505_);
v___x_4508_ = v_reuseFailAlloc_4510_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
lean_object* v___x_4509_; 
v___x_4509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4509_, 0, v___y_4503_);
v_fst_4462_ = v___x_4508_;
v_snd_4463_ = v___x_4509_;
v___y_4464_ = v___y_4433_;
v___y_4465_ = v___y_4434_;
v___y_4466_ = v___y_4435_;
v___y_4467_ = v___y_4436_;
v___y_4468_ = v___y_4437_;
v___y_4469_ = v___y_4438_;
goto v___jp_4461_;
}
}
else
{
uint8_t v_tag_4511_; 
lean_dec(v___y_4503_);
lean_del_object(v___x_4492_);
lean_dec_ref(v_a_4489_);
lean_dec(v_ref_4488_);
lean_dec(v_fst_4459_);
lean_dec_ref(v_cs_4432_);
lean_dec(v_i_4431_);
v_tag_4511_ = 1;
struct lean_results_1 _res = {v___y_4505_, v_tag_4511_};
return _res;
}
}
else
{
uint8_t v_tag_4512_; 
lean_dec_ref_known(v___x_4502_, 3);
lean_del_object(v___x_4492_);
lean_dec_ref(v_a_4489_);
lean_dec(v_ref_4488_);
lean_dec(v_fst_4459_);
lean_dec_ref(v_cs_4432_);
lean_dec(v_i_4431_);
v_tag_4512_ = 1;
struct lean_results_1 _res = {v___y_4503_, v_tag_4512_};
return _res;
}
}
}
else
{
lean_object* v___x_4514_; 
v___x_4514_ = lean_box(0);
v_fst_4462_ = v_b_4487_;
v_snd_4463_ = v___x_4514_;
v___y_4464_ = v___y_4433_;
v___y_4465_ = v___y_4434_;
v___y_4466_ = v___y_4435_;
v___y_4467_ = v___y_4436_;
v___y_4468_ = v___y_4437_;
v___y_4469_ = v___y_4438_;
goto v___jp_4461_;
}
v___jp_4461_:
{
lean_object* v___y_4470_; uint8_t v___y_4471_; 
lean_inc(v_snd_4463_);
lean_inc(v_snd_4460_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v_snd_4460_, v_snd_4463_, v___x_4456_, v___x_4456_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
v___y_4470_ = _res.v0;
v___y_4471_ = _res.v1;
}
if (v___y_4471_ == 0)
{
lean_object* v___x_4472_; lean_object* v___y_4473_; uint8_t v___y_4474_; 
v___x_4472_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_ensureHasType(v_snd_4463_, v___y_4470_, v___x_4472_, v___x_4472_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
v___y_4473_ = _res.v0;
v___y_4474_ = _res.v1;
}
if (v___y_4474_ == 0)
{
lean_object* v___x_4475_; 
v___x_4475_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v_fst_4462_);
if (!lean_is_scalar(v_fst_4459_))
{
lean_object* v_val_4476_; lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4484_; 
v_val_4476_ = lean_ctor_get(v_fst_4459_, 0);
v_isSharedCheck_4484_ = !lean_is_exclusive(v_fst_4459_);
if (v_isSharedCheck_4484_ == 0)
{
v___x_4478_ = v_fst_4459_;
v_isShared_4479_ = v_isSharedCheck_4484_;
goto v_resetjp_4477_;
}
else
{
lean_inc(v_val_4476_);
lean_dec(v_fst_4459_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4484_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4480_; lean_object* v___x_4482_; 
v___x_4480_ = l_Lean_TSyntax_getId(v_val_4476_);
lean_dec(v_val_4476_);
if (v_isShared_4479_ == 0)
{
lean_ctor_set(v___x_4478_, 0, v___x_4480_);
v___x_4482_ = v___x_4478_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v___x_4480_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
v___y_4441_ = v___y_4473_;
v___y_4442_ = v___x_4475_;
v___y_4443_ = v_fst_4462_;
v___y_4444_ = v___x_4482_;
goto v___jp_4440_;
}
}
}
else
{
v___y_4441_ = v___y_4473_;
v___y_4442_ = v___x_4475_;
v___y_4443_ = v_fst_4462_;
v___y_4444_ = v___x_4472_;
goto v___jp_4440_;
}
}
else
{
uint8_t v_tag_4485_; 
lean_dec_ref(v_fst_4462_);
lean_dec(v_fst_4459_);
lean_dec_ref(v_cs_4432_);
lean_dec(v_i_4431_);
v_tag_4485_ = 1;
struct lean_results_1 _res = {v___y_4473_, v_tag_4485_};
return _res;
}
}
else
{
uint8_t v_tag_4486_; 
lean_dec(v_snd_4463_);
lean_dec_ref(v_fst_4462_);
lean_dec(v_fst_4459_);
lean_dec_ref(v_cs_4432_);
lean_dec(v_i_4431_);
v_tag_4486_ = 1;
struct lean_results_1 _res = {v___y_4470_, v_tag_4486_};
return _res;
}
}
}
}
v___jp_4440_:
{
lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; 
v___x_4445_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4445_, 0, v___y_4441_);
lean_ctor_set(v___x_4445_, 1, v___y_4442_);
lean_ctor_set(v___x_4445_, 2, v___y_4444_);
v___x_4446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4446_, 0, v___y_4443_);
lean_ctor_set(v___x_4446_, 1, v___x_4445_);
v___x_4447_ = lean_unsigned_to_nat(1u);
v___x_4448_ = lean_nat_add(v_i_4431_, v___x_4447_);
lean_dec(v_i_4431_);
v___x_4449_ = lean_array_push(v_cs_4432_, v___x_4446_);
v_i_4431_ = v___x_4448_;
v_cs_4432_ = v___x_4449_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0___boxed(lean_object* v_as_4515_, lean_object* v_bs_4516_, lean_object* v_i_4517_, lean_object* v_cs_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_){
_start:
{
lean_object* v_res_4526_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0(v_as_4515_, v_bs_4516_, v_i_4517_, v_cs_4518_, v___y_4519_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_);
v_res_4526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4526_, 0, _res.v0);
}
lean_dec(v___y_4524_);
lean_dec_ref(v___y_4523_);
lean_dec(v___y_4522_);
lean_dec_ref(v___y_4521_);
lean_dec(v___y_4520_);
lean_dec_ref(v___y_4519_);
lean_dec_ref(v_bs_4516_);
lean_dec_ref(v_as_4515_);
return v_res_4526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases___lam__0(lean_object* v_tgts_4529_, lean_object* v_g_4530_, lean_object* v_pats_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_){
_start:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___y_4542_; uint8_t v___y_4543_; 
v___x_4539_ = lean_array_mk(v_pats_4531_);
v___x_4540_ = lean_unsigned_to_nat(0u);
v___x_4541_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_rcases___lam__0___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Tactic_RCases_rcases_spec__0(v_tgts_4529_, v___x_4539_, v___x_4540_, v___x_4541_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_);
v___y_4542_ = _res.v0;
v___y_4543_ = _res.v1;
}
lean_dec_ref(v___x_4539_);
if (v___y_4543_ == 0)
{
lean_object* v___x_4544_; lean_object* v_fst_4545_; lean_object* v_snd_4546_; lean_object* v___y_4547_; uint8_t v___y_4548_; 
v___x_4544_ = l_Array_unzip___redArg(v___y_4542_);
lean_dec(v___y_4542_);
v_fst_4545_ = lean_ctor_get(v___x_4544_, 0);
lean_inc(v_fst_4545_);
v_snd_4546_ = lean_ctor_get(v___x_4544_, 1);
lean_inc(v_snd_4546_);
lean_dec_ref(v___x_4544_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_generalizeExceptFVar(v_g_4530_, v_snd_4546_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_);
v___y_4547_ = _res.v0;
v___y_4548_ = _res.v1;
}
lean_dec(v_snd_4546_);
if (v___y_4548_ == 0)
{
lean_object* v_snd_4549_; lean_object* v_fst_4550_; lean_object* v_fst_4551_; lean_object* v_snd_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___y_4560_; uint8_t v___y_4561_; 
v_snd_4549_ = lean_ctor_get(v___y_4547_, 1);
lean_inc(v_snd_4549_);
v_fst_4550_ = lean_ctor_get(v___y_4547_, 0);
lean_inc(v_fst_4550_);
lean_dec(v___y_4547_);
v_fst_4551_ = lean_ctor_get(v_snd_4549_, 0);
lean_inc(v_fst_4551_);
v_snd_4552_ = lean_ctor_get(v_snd_4549_, 1);
lean_inc(v_snd_4552_);
lean_dec(v_snd_4549_);
v___x_4553_ = lean_array_get_size(v_tgts_4529_);
v___x_4554_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_RCases_rcases_spec__1(v_tgts_4529_, v___x_4540_, v___x_4553_);
v___x_4555_ = l_Array_zip___redArg(v___x_4554_, v_fst_4551_);
lean_dec(v_fst_4551_);
lean_dec_ref(v___x_4554_);
v___x_4556_ = lean_box(0);
v___x_4557_ = l_Array_zip___redArg(v_fst_4545_, v_fst_4550_);
lean_dec(v_fst_4550_);
lean_dec(v_fst_4545_);
v___x_4558_ = lean_array_to_list(v___x_4557_);
v___x_4559_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_finish___boxed), 12, 1);
lean_closure_set(v___x_4559_, 0, v___x_4555_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesContinue___redArg(v_snd_4552_, v___x_4556_, v___x_4541_, v___x_4541_, v___x_4558_, v___x_4559_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_);
v___y_4560_ = _res.v0;
v___y_4561_ = _res.v1;
}
if (v___y_4561_ == 0)
{
lean_object* v___x_4562_; uint8_t v_tag_4563_; 
v___x_4562_ = lean_array_to_list(v___y_4560_);
v_tag_4563_ = 0;
struct lean_results_1 _res = {v___x_4562_, v_tag_4563_};
return _res;
}
else
{
uint8_t v_tag_4564_; 
v_tag_4564_ = 1;
struct lean_results_1 _res = {v___y_4560_, v_tag_4564_};
return _res;
}
}
else
{
uint8_t v_tag_4565_; 
lean_dec(v_fst_4545_);
v_tag_4565_ = 1;
struct lean_results_1 _res = {v___y_4547_, v_tag_4565_};
return _res;
}
}
else
{
uint8_t v_tag_4566_; 
lean_dec(v_g_4530_);
v_tag_4566_ = 1;
struct lean_results_1 _res = {v___y_4542_, v_tag_4566_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___lam__0___boxed(lean_object* v_tgts_4567_, lean_object* v_g_4568_, lean_object* v_pats_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v_res_4577_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rcases___lam__0(v_tgts_4567_, v_g_4568_, v_pats_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_);
v_res_4577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4577_, 0, _res.v0);
}
lean_dec(v___y_4575_);
lean_dec_ref(v___y_4574_);
lean_dec(v___y_4573_);
lean_dec_ref(v___y_4572_);
lean_dec(v___y_4571_);
lean_dec_ref(v___y_4570_);
lean_dec_ref(v_tgts_4567_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2(lean_object* v___x_4578_, size_t v_sz_4579_, size_t v_i_4580_, lean_object* v_bs_4581_){
_start:
{
uint8_t v___x_4582_; 
v___x_4582_ = lean_usize_dec_lt(v_i_4580_, v_sz_4579_);
if (v___x_4582_ == 0)
{
return v_bs_4581_;
}
else
{
lean_object* v___x_4583_; uint8_t v___x_4584_; lean_object* v___x_4585_; lean_object* v_bs_x27_4586_; uint8_t v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; size_t v___x_4590_; size_t v___x_4591_; lean_object* v___x_4592_; 
v___x_4583_ = lean_unsigned_to_nat(1u);
v___x_4584_ = lean_nat_dec_eq(v___x_4578_, v___x_4583_);
v___x_4585_ = lean_unsigned_to_nat(0u);
v_bs_x27_4586_ = lean_array_uset(v_bs_4581_, v_i_4580_, v___x_4585_);
v___x_4587_ = 0;
v___x_4588_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg___lam__4___closed__1));
v___x_4589_ = lean_alloc_ctor(0, 1, 7);
lean_ctor_set(v___x_4589_, 0, v___x_4588_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1, v___x_4587_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 1, v___x_4584_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 2, v___x_4584_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 3, v___x_4584_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 4, v___x_4584_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 5, v___x_4584_);
lean_ctor_set_uint8(v___x_4589_, sizeof(void*)*1 + 6, v___x_4584_);
v___x_4590_ = ((size_t)1ULL);
v___x_4591_ = lean_usize_add(v_i_4580_, v___x_4590_);
v___x_4592_ = lean_array_uset(v_bs_x27_4586_, v_i_4580_, v___x_4589_);
v_i_4580_ = v___x_4591_;
v_bs_4581_ = v___x_4592_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2___boxed(lean_object* v___x_4594_, lean_object* v_sz_4595_, lean_object* v_i_4596_, lean_object* v_bs_4597_){
_start:
{
size_t v_sz_boxed_4598_; size_t v_i_boxed_4599_; lean_object* v_res_4600_; 
v_sz_boxed_4598_ = lean_unbox_usize(v_sz_4595_);
lean_dec(v_sz_4595_);
v_i_boxed_4599_ = lean_unbox_usize(v_i_4596_);
lean_dec(v_i_4596_);
v_res_4600_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2(v___x_4594_, v_sz_boxed_4598_, v_i_boxed_4599_, v_bs_4597_);
lean_dec(v___x_4594_);
return v_res_4600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases___lam__1(uint8_t v___x_4601_, lean_object* v___x_4602_, lean_object* v_pat_4603_, lean_object* v_tgts_4604_, lean_object* v___x_4605_, lean_object* v___f_4606_, lean_object* v_g_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
if (v___x_4601_ == 0)
{
lean_object* v___x_4615_; uint8_t v___x_4616_; lean_object* v___y_4618_; 
lean_dec(v_g_4607_);
v___x_4615_ = lean_unsigned_to_nat(1u);
v___x_4616_ = lean_nat_dec_eq(v___x_4602_, v___x_4615_);
if (v___x_4616_ == 0)
{
lean_object* v_ref_4627_; 
v_ref_4627_ = lean_ctor_get(v_pat_4603_, 0);
lean_inc(v_ref_4627_);
v___y_4618_ = v_ref_4627_;
goto v___jp_4617_;
}
else
{
lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; 
lean_dec_ref(v_tgts_4604_);
v___x_4628_ = lean_box(0);
v___x_4629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4629_, 0, v_pat_4603_);
lean_ctor_set(v___x_4629_, 1, v___x_4628_);
lean_inc(v___y_4613_);
lean_inc_ref(v___y_4612_);
lean_inc(v___y_4611_);
lean_inc_ref(v___y_4610_);
lean_inc(v___y_4609_);
lean_inc_ref(v___y_4608_);
v___x_4630_ = lean_apply_8(v___f_4606_, v___x_4629_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4630_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4630_);
lean_dec_ref(v___x_4630_);
return _res;
}
v___jp_4617_:
{
lean_object* v___x_4619_; lean_object* v_snd_4620_; size_t v_sz_4621_; size_t v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v_snd_4625_; lean_object* v___x_4626_; 
v___x_4619_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_asTuple(v_pat_4603_);
v_snd_4620_ = lean_ctor_get(v___x_4619_, 1);
lean_inc(v_snd_4620_);
lean_dec_ref(v___x_4619_);
v_sz_4621_ = lean_array_size(v_tgts_4604_);
v___x_4622_ = ((size_t)0ULL);
v___x_4623_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_RCases_rcases_spec__2(v___x_4602_, v_sz_4621_, v___x_4622_, v_tgts_4604_);
v___x_4624_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructor(v___y_4618_, v___x_4623_, v___x_4616_, v___x_4605_, v_snd_4620_);
lean_dec_ref(v___x_4623_);
v_snd_4625_ = lean_ctor_get(v___x_4624_, 1);
lean_inc(v_snd_4625_);
lean_dec_ref(v___x_4624_);
lean_inc(v___y_4613_);
lean_inc_ref(v___y_4612_);
lean_inc(v___y_4611_);
lean_inc_ref(v___y_4610_);
lean_inc(v___y_4609_);
lean_inc_ref(v___y_4608_);
v___x_4626_ = lean_apply_8(v___f_4606_, v_snd_4625_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4626_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4626_);
lean_dec_ref(v___x_4626_);
return _res;
}
}
else
{
lean_object* v___x_4631_; lean_object* v___x_4632_; uint8_t v_tag_4633_; 
lean_dec_ref(v___f_4606_);
lean_dec_ref(v_tgts_4604_);
lean_dec_ref(v_pat_4603_);
v___x_4631_ = lean_box(0);
v___x_4632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4632_, 0, v_g_4607_);
lean_ctor_set(v___x_4632_, 1, v___x_4631_);
v_tag_4633_ = 0;
struct lean_results_1 _res = {v___x_4632_, v_tag_4633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___lam__1___boxed(lean_object* v___x_4634_, lean_object* v___x_4635_, lean_object* v_pat_4636_, lean_object* v_tgts_4637_, lean_object* v___x_4638_, lean_object* v___f_4639_, lean_object* v_g_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
uint8_t v___x_3784__boxed_4648_; lean_object* v_res_4649_; 
v___x_3784__boxed_4648_ = lean_unbox(v___x_4634_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rcases___lam__1(v___x_3784__boxed_4648_, v___x_4635_, v_pat_4636_, v_tgts_4637_, v___x_4638_, v___f_4639_, v_g_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_);
v_res_4649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4649_, 0, _res.v0);
}
lean_dec(v___y_4646_);
lean_dec_ref(v___y_4645_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
lean_dec(v___y_4642_);
lean_dec_ref(v___y_4641_);
lean_dec(v___x_4638_);
lean_dec(v___x_4635_);
return v_res_4649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rcases(lean_object* v_tgts_4650_, lean_object* v_pat_4651_, lean_object* v_g_4652_, lean_object* v_a_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_, lean_object* v_a_4658_){
_start:
{
lean_object* v___f_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; uint8_t v___x_4663_; lean_object* v___x_4664_; lean_object* v___y_4665_; uint8_t v___x_4666_; 
lean_inc(v_g_4652_);
lean_inc_ref(v_tgts_4650_);
v___f_4660_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_RCases_rcases___lam__0___boxed), 10, 2);
lean_closure_set(v___f_4660_, 0, v_tgts_4650_);
lean_closure_set(v___f_4660_, 1, v_g_4652_);
v___x_4661_ = lean_array_get_size(v_tgts_4650_);
v___x_4662_ = lean_unsigned_to_nat(0u);
v___x_4663_ = lean_nat_dec_eq(v___x_4661_, v___x_4662_);
v___x_4664_ = lean_box(v___x_4663_);
v___y_4665_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_RCases_rcases___lam__1___boxed), 14, 7);
lean_closure_set(v___y_4665_, 0, v___x_4664_);
lean_closure_set(v___y_4665_, 1, v___x_4661_);
lean_closure_set(v___y_4665_, 2, v_pat_4651_);
lean_closure_set(v___y_4665_, 3, v_tgts_4650_);
lean_closure_set(v___y_4665_, 4, v___x_4662_);
lean_closure_set(v___y_4665_, 5, v___f_4660_);
lean_closure_set(v___y_4665_, 6, v_g_4652_);
v___x_4666_ = 1;
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___y_4665_, v___x_4666_, v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_, v_a_4657_, v_a_4658_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rcases___boxed(lean_object* v_tgts_4669_, lean_object* v_pat_4670_, lean_object* v_g_4671_, lean_object* v_a_4672_, lean_object* v_a_4673_, lean_object* v_a_4674_, lean_object* v_a_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_){
_start:
{
lean_object* v_res_4679_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rcases(v_tgts_4669_, v_pat_4670_, v_g_4671_, v_a_4672_, v_a_4673_, v_a_4674_, v_a_4675_, v_a_4676_, v_a_4677_);
v_res_4679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4679_, 0, _res.v0);
}
lean_dec(v_a_4677_);
lean_dec_ref(v_a_4676_);
lean_dec(v_a_4675_);
lean_dec_ref(v_a_4674_);
lean_dec(v_a_4673_);
lean_dec_ref(v_a_4672_);
return v_res_4679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0(lean_object* v_ty_4684_, lean_object* v_g_4685_, lean_object* v_pat_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_){
_start:
{
lean_object* v___y_4694_; uint8_t v___y_4695_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v_ty_4684_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4694_ = _res.v0;
v___y_4695_ = _res.v1;
}
if (v___y_4695_ == 0)
{
lean_object* v___x_4696_; uint8_t v___x_4697_; lean_object* v___x_4698_; lean_object* v___y_4699_; uint8_t v___y_4700_; 
lean_inc(v___y_4694_);
v___x_4696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4696_, 0, v___y_4694_);
v___x_4697_ = 0;
v___x_4698_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_4696_, v___x_4697_, v___x_4698_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4699_ = _res.v0;
v___y_4700_ = _res.v1;
}
if (v___y_4700_ == 0)
{
lean_object* v___y_4702_; lean_object* v___x_4729_; 
v___x_4729_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v_pat_4686_);
if (!lean_is_scalar(v___x_4729_))
{
lean_object* v_val_4730_; 
v_val_4730_ = lean_ctor_get(v___x_4729_, 0);
lean_inc(v_val_4730_);
lean_dec_ref_known(v___x_4729_, 1);
v___y_4702_ = v_val_4730_;
goto v___jp_4701_;
}
else
{
v___y_4702_ = v___x_4698_;
goto v___jp_4701_;
}
v___jp_4701_:
{
lean_object* v___y_4703_; uint8_t v___y_4704_; 
lean_inc(v___y_4699_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_g_4685_, v___y_4702_, v___y_4694_, v___y_4699_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4703_ = _res.v0;
v___y_4704_ = _res.v1;
}
if (v___y_4704_ == 0)
{
uint8_t v___x_4705_; lean_object* v___y_4706_; uint8_t v___y_4707_; 
v___x_4705_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_4703_, v___x_4705_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4706_ = _res.v0;
v___y_4707_ = _res.v1;
}
if (v___y_4707_ == 0)
{
lean_object* v_fst_4708_; lean_object* v_snd_4709_; lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4726_; 
v_fst_4708_ = lean_ctor_get(v___y_4706_, 0);
v_snd_4709_ = lean_ctor_get(v___y_4706_, 1);
v_isSharedCheck_4726_ = !lean_is_exclusive(v___y_4706_);
if (v_isSharedCheck_4726_ == 0)
{
v___x_4711_ = v___y_4706_;
v_isShared_4712_ = v_isSharedCheck_4726_;
goto v_resetjp_4710_;
}
else
{
lean_inc(v_snd_4709_);
lean_inc(v_fst_4708_);
lean_dec(v___y_4706_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4726_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___y_4717_; uint8_t v___y_4718_; 
v___x_4713_ = lean_box(0);
v___x_4714_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0));
v___x_4715_ = l_Lean_Expr_fvar___override(v_fst_4708_);
v___x_4716_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_snd_4709_, v___x_4713_, v___x_4714_, v___x_4715_, v___x_4714_, v_pat_4686_, v___x_4716_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4717_ = _res.v0;
v___y_4718_ = _res.v1;
}
lean_dec_ref(v___x_4715_);
if (v___y_4718_ == 0)
{
lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4722_; 
v___x_4719_ = l_Lean_Expr_mvarId_x21(v___y_4699_);
lean_dec(v___y_4699_);
v___x_4720_ = lean_array_to_list(v___y_4717_);
if (v_isShared_4712_ == 0)
{
lean_ctor_set_tag(v___x_4711_, 1);
lean_ctor_set(v___x_4711_, 1, v___x_4720_);
lean_ctor_set(v___x_4711_, 0, v___x_4719_);
v___x_4722_ = v___x_4711_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4724_; 
v_reuseFailAlloc_4724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4724_, 0, v___x_4719_);
lean_ctor_set(v_reuseFailAlloc_4724_, 1, v___x_4720_);
v___x_4722_ = v_reuseFailAlloc_4724_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
uint8_t v_tag_4723_; 
v_tag_4723_ = 0;
struct lean_results_1 _res = {v___x_4722_, v_tag_4723_};
return _res;
}
}
else
{
uint8_t v_tag_4725_; 
lean_del_object(v___x_4711_);
lean_dec(v___y_4699_);
v_tag_4725_ = 1;
struct lean_results_1 _res = {v___y_4717_, v_tag_4725_};
return _res;
}
}
}
else
{
uint8_t v_tag_4727_; 
lean_dec(v___y_4699_);
lean_dec_ref(v_pat_4686_);
v_tag_4727_ = 1;
struct lean_results_1 _res = {v___y_4706_, v_tag_4727_};
return _res;
}
}
else
{
uint8_t v_tag_4728_; 
lean_dec(v___y_4699_);
lean_dec_ref(v_pat_4686_);
v_tag_4728_ = 1;
struct lean_results_1 _res = {v___y_4703_, v_tag_4728_};
return _res;
}
}
}
else
{
uint8_t v_tag_4731_; 
lean_dec(v___y_4694_);
lean_dec_ref(v_pat_4686_);
lean_dec(v_g_4685_);
v_tag_4731_ = 1;
struct lean_results_1 _res = {v___y_4699_, v_tag_4731_};
return _res;
}
}
else
{
uint8_t v_tag_4732_; 
lean_dec_ref(v_pat_4686_);
lean_dec(v_g_4685_);
v_tag_4732_ = 1;
struct lean_results_1 _res = {v___y_4694_, v_tag_4732_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___boxed(lean_object* v_ty_4733_, lean_object* v_g_4734_, lean_object* v_pat_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v_res_4743_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0(v_ty_4733_, v_g_4734_, v_pat_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_, v___y_4740_, v___y_4741_);
v_res_4743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4743_, 0, _res.v0);
}
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec_ref(v___y_4736_);
return v_res_4743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone(lean_object* v_pat_4744_, lean_object* v_ty_4745_, lean_object* v_g_4746_, lean_object* v_a_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_, lean_object* v_a_4752_){
_start:
{
lean_object* v___f_4754_; uint8_t v___x_4755_; 
v___f_4754_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4754_, 0, v_ty_4745_);
lean_closure_set(v___f_4754_, 1, v_g_4746_);
lean_closure_set(v___f_4754_, 2, v_pat_4744_);
v___x_4755_ = 1;
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___f_4754_, v___x_4755_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_, v_a_4752_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___boxed(lean_object* v_pat_4758_, lean_object* v_ty_4759_, lean_object* v_g_4760_, lean_object* v_a_4761_, lean_object* v_a_4762_, lean_object* v_a_4763_, lean_object* v_a_4764_, lean_object* v_a_4765_, lean_object* v_a_4766_, lean_object* v_a_4767_){
_start:
{
lean_object* v_res_4768_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone(v_pat_4758_, v_ty_4759_, v_g_4760_, v_a_4761_, v_a_4762_, v_a_4763_, v_a_4764_, v_a_4765_, v_a_4766_);
v_res_4768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4768_, 0, _res.v0);
}
lean_dec(v_a_4766_);
lean_dec_ref(v_a_4765_);
lean_dec(v_a_4764_);
lean_dec_ref(v_a_4763_);
lean_dec(v_a_4762_);
lean_dec_ref(v_a_4761_);
return v_res_4768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat(lean_object* v_pat_4779_, lean_object* v_acc_4780_, lean_object* v_ty_x3f_4781_){
_start:
{
lean_object* v___x_4782_; uint8_t v___x_4783_; 
v___x_4782_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1));
lean_inc(v_pat_4779_);
v___x_4783_ = l_Lean_Syntax_isOfKind(v_pat_4779_, v___x_4782_);
if (v___x_4783_ == 0)
{
lean_object* v___x_4784_; uint8_t v___x_4785_; 
v___x_4784_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1));
lean_inc(v_pat_4779_);
v___x_4785_ = l_Lean_Syntax_isOfKind(v_pat_4779_, v___x_4784_);
if (v___x_4785_ == 0)
{
lean_dec(v_ty_x3f_4781_);
lean_dec(v_pat_4779_);
return v_acc_4780_;
}
else
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; uint8_t v___x_4790_; 
v___x_4786_ = lean_unsigned_to_nat(1u);
v___x_4787_ = l_Lean_Syntax_getArg(v_pat_4779_, v___x_4786_);
v___x_4788_ = lean_unsigned_to_nat(2u);
v___x_4789_ = l_Lean_Syntax_getArg(v_pat_4779_, v___x_4788_);
lean_dec(v_pat_4779_);
v___x_4790_ = l_Lean_Syntax_isNone(v___x_4789_);
if (v___x_4790_ == 0)
{
uint8_t v___x_4791_; 
lean_dec(v_ty_x3f_4781_);
lean_inc(v___x_4789_);
v___x_4791_ = l_Lean_Syntax_matchesNull(v___x_4789_, v___x_4788_);
if (v___x_4791_ == 0)
{
lean_dec(v___x_4789_);
lean_dec(v___x_4787_);
return v_acc_4780_;
}
else
{
lean_object* v_ty_x3f_x27_4792_; lean_object* v___x_4793_; lean_object* v_pats_4794_; lean_object* v___x_4795_; 
v_ty_x3f_x27_4792_ = l_Lean_Syntax_getArg(v___x_4789_, v___x_4786_);
lean_dec(v___x_4789_);
v___x_4793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4793_, 0, v_ty_x3f_x27_4792_);
v_pats_4794_ = l_Lean_Syntax_getArgs(v___x_4787_);
lean_dec(v___x_4787_);
v___x_4795_ = l_Lean_Elab_Tactic_RCases_expandRIntroPats(v_pats_4794_, v_acc_4780_, v___x_4793_);
lean_dec_ref(v_pats_4794_);
return v___x_4795_;
}
}
else
{
lean_object* v_pats_4796_; lean_object* v___x_4797_; 
lean_dec(v___x_4789_);
v_pats_4796_ = l_Lean_Syntax_getArgs(v___x_4787_);
lean_dec(v___x_4787_);
v___x_4797_ = l_Lean_Elab_Tactic_RCases_expandRIntroPats(v_pats_4796_, v_acc_4780_, v_ty_x3f_4781_);
lean_dec_ref(v_pats_4796_);
return v___x_4797_;
}
}
}
else
{
lean_object* v___x_4798_; lean_object* v_p_4799_; 
v___x_4798_ = lean_unsigned_to_nat(0u);
v_p_4799_ = l_Lean_Syntax_getArg(v_pat_4779_, v___x_4798_);
lean_dec(v_pat_4779_);
if (!lean_is_scalar(v_ty_x3f_4781_))
{
lean_object* v_val_4801_; lean_object* v___x_4802_; lean_object* v_ref_4803_; uint8_t v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; 
v_val_4801_ = lean_ctor_get(v_ty_x3f_4781_, 0);
lean_inc(v_val_4801_);
lean_dec_ref_known(v_ty_x3f_4781_, 1);
v___x_4802_ = lean_box(0);
v_ref_4803_ = l_Lean_replaceRef(v_p_4799_, v___x_4802_);
v___x_4804_ = 0;
v___x_4805_ = l_Lean_SourceInfo_fromRef(v_ref_4803_, v___x_4804_);
lean_dec(v_ref_4803_);
v___x_4806_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse___closed__9));
v___x_4807_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__2));
lean_inc_n(v___x_4805_, 7);
v___x_4808_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4808_, 0, v___x_4805_);
lean_ctor_set(v___x_4808_, 1, v___x_4807_);
v___x_4809_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___closed__1));
v___x_4810_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1));
v___x_4811_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__3));
v___x_4812_ = l_Lean_Syntax_node1(v___x_4805_, v___x_4811_, v_p_4799_);
v___x_4813_ = l_Lean_Syntax_node1(v___x_4805_, v___x_4810_, v___x_4812_);
v___x_4814_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__3));
v___x_4815_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4815_, 0, v___x_4805_);
lean_ctor_set(v___x_4815_, 1, v___x_4814_);
v___x_4816_ = l_Lean_Syntax_node2(v___x_4805_, v___x_4811_, v___x_4815_, v_val_4801_);
v___x_4817_ = l_Lean_Syntax_node2(v___x_4805_, v___x_4809_, v___x_4813_, v___x_4816_);
v___x_4818_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__4));
v___x_4819_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4819_, 0, v___x_4805_);
lean_ctor_set(v___x_4819_, 1, v___x_4818_);
v___x_4820_ = l_Lean_Syntax_node3(v___x_4805_, v___x_4806_, v___x_4808_, v___x_4817_, v___x_4819_);
v___x_4821_ = lean_array_push(v_acc_4780_, v___x_4820_);
return v___x_4821_;
}
else
{
lean_object* v___x_4800_; 
v___x_4800_ = lean_array_push(v_acc_4780_, v_p_4799_);
return v___x_4800_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1(lean_object* v_ty_x3f_4822_, lean_object* v_as_4823_, size_t v_i_4824_, size_t v_stop_4825_, lean_object* v_b_4826_){
_start:
{
uint8_t v___x_4827_; 
v___x_4827_ = lean_usize_dec_eq(v_i_4824_, v_stop_4825_);
if (v___x_4827_ == 0)
{
lean_object* v___x_4828_; lean_object* v___x_4829_; size_t v___x_4830_; size_t v___x_4831_; 
v___x_4828_ = lean_array_uget_borrowed(v_as_4823_, v_i_4824_);
lean_inc(v_ty_x3f_4822_);
lean_inc(v___x_4828_);
v___x_4829_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat(v___x_4828_, v_b_4826_, v_ty_x3f_4822_);
v___x_4830_ = ((size_t)1ULL);
v___x_4831_ = lean_usize_add(v_i_4824_, v___x_4830_);
v_i_4824_ = v___x_4831_;
v_b_4826_ = v___x_4829_;
goto _start;
}
else
{
lean_dec(v_ty_x3f_4822_);
return v_b_4826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_expandRIntroPats(lean_object* v_pats_4833_, lean_object* v_acc_4834_, lean_object* v_ty_x3f_4835_){
_start:
{
lean_object* v___x_4836_; lean_object* v___x_4837_; uint8_t v___x_4838_; 
v___x_4836_ = lean_unsigned_to_nat(0u);
v___x_4837_ = lean_array_get_size(v_pats_4833_);
v___x_4838_ = lean_nat_dec_lt(v___x_4836_, v___x_4837_);
if (v___x_4838_ == 0)
{
lean_dec(v_ty_x3f_4835_);
return v_acc_4834_;
}
else
{
size_t v___x_4839_; size_t v___x_4840_; lean_object* v___x_4841_; 
v___x_4839_ = ((size_t)0ULL);
v___x_4840_ = lean_usize_of_nat(v___x_4837_);
v___x_4841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1(v_ty_x3f_4835_, v_pats_4833_, v___x_4839_, v___x_4840_, v_acc_4834_);
return v___x_4841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_expandRIntroPats___boxed(lean_object* v_pats_4842_, lean_object* v_acc_4843_, lean_object* v_ty_x3f_4844_){
_start:
{
lean_object* v_res_4845_; 
v_res_4845_ = l_Lean_Elab_Tactic_RCases_expandRIntroPats(v_pats_4842_, v_acc_4843_, v_ty_x3f_4844_);
lean_dec_ref(v_pats_4842_);
return v_res_4845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1___boxed(lean_object* v_ty_x3f_4846_, lean_object* v_as_4847_, lean_object* v_i_4848_, lean_object* v_stop_4849_, lean_object* v_b_4850_){
_start:
{
size_t v_i_boxed_4851_; size_t v_stop_boxed_4852_; lean_object* v_res_4853_; 
v_i_boxed_4851_ = lean_unbox_usize(v_i_4848_);
lean_dec(v_i_4848_);
v_stop_boxed_4852_ = lean_unbox_usize(v_stop_4849_);
lean_dec(v_stop_4849_);
v_res_4853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_RCases_expandRIntroPats_spec__1(v_ty_x3f_4846_, v_as_4847_, v_i_boxed_4851_, v_stop_boxed_4852_, v_b_4850_);
lean_dec_ref(v_as_4847_);
return v_res_4853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg(){
_start:
{
lean_object* v___x_4855_; uint8_t v_tag_4856_; 
v___x_4855_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0);
v_tag_4856_ = 1;
struct lean_results_1 _res = {v___x_4855_, v_tag_4856_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg___boxed(lean_object* v___y_4857_){
_start:
{
lean_object* v_res_4858_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg();
v_res_4858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4858_, 0, _res.v0);
}
return v_res_4858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg___boxed(lean_object* v_ref_4859_, lean_object* v_pats_4860_, lean_object* v_ty_x3f_4861_, lean_object* v_cont_4862_, lean_object* v_i_4863_, lean_object* v_g_4864_, lean_object* v_fs_4865_, lean_object* v_clears_4866_, lean_object* v_a_4867_, lean_object* v_a_4868_, lean_object* v_a_4869_, lean_object* v_a_4870_, lean_object* v_a_4871_, lean_object* v_a_4872_, lean_object* v_a_4873_, lean_object* v_a_4874_){
_start:
{
lean_object* v_res_4875_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg(v_ref_4859_, v_pats_4860_, v_ty_x3f_4861_, v_cont_4862_, v_i_4863_, v_g_4864_, v_fs_4865_, v_clears_4866_, v_a_4867_, v_a_4868_, v_a_4869_, v_a_4870_, v_a_4871_, v_a_4872_, v_a_4873_);
v_res_4875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4875_, 0, _res.v0);
}
lean_dec(v_a_4873_);
lean_dec_ref(v_a_4872_);
lean_dec(v_a_4871_);
lean_dec_ref(v_a_4870_);
lean_dec(v_a_4869_);
lean_dec_ref(v_a_4868_);
lean_dec(v_i_4863_);
return v_res_4875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___boxed(lean_object** _args){
lean_object* v_00_u03b1_4876_ = _args[0];
lean_object* v_ref_4877_ = _args[1];
lean_object* v_pats_4878_ = _args[2];
lean_object* v_ty_x3f_4879_ = _args[3];
lean_object* v_cont_4880_ = _args[4];
lean_object* v_i_4881_ = _args[5];
lean_object* v_g_4882_ = _args[6];
lean_object* v_fs_4883_ = _args[7];
lean_object* v_clears_4884_ = _args[8];
lean_object* v_a_4885_ = _args[9];
lean_object* v_a_4886_ = _args[10];
lean_object* v_a_4887_ = _args[11];
lean_object* v_a_4888_ = _args[12];
lean_object* v_a_4889_ = _args[13];
lean_object* v_a_4890_ = _args[14];
lean_object* v_a_4891_ = _args[15];
lean_object* v_a_4892_ = _args[16];
_start:
{
lean_object* v_res_4893_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop(v_00_u03b1_4876_, v_ref_4877_, v_pats_4878_, v_ty_x3f_4879_, v_cont_4880_, v_i_4881_, v_g_4882_, v_fs_4883_, v_clears_4884_, v_a_4885_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_);
v_res_4893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4893_, 0, _res.v0);
}
lean_dec(v_a_4891_);
lean_dec_ref(v_a_4890_);
lean_dec(v_a_4889_);
lean_dec_ref(v_a_4888_);
lean_dec(v_a_4887_);
lean_dec_ref(v_a_4886_);
lean_dec(v_i_4881_);
return v_res_4893_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(lean_object* v_g_4894_, lean_object* v_fs_4895_, lean_object* v_clears_4896_, lean_object* v_ref_4897_, lean_object* v_pats_4898_, lean_object* v_ty_x3f_4899_, lean_object* v_a_4900_, lean_object* v_cont_4901_, lean_object* v_a_4902_, lean_object* v_a_4903_, lean_object* v_a_4904_, lean_object* v_a_4905_, lean_object* v_a_4906_, lean_object* v_a_4907_){
_start:
{
lean_object* v___x_4909_; lean_object* v___x_4910_; 
v___x_4909_ = lean_unsigned_to_nat(0u);
lean_inc(v_g_4894_);
v___x_4910_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___boxed), 17, 10);
lean_closure_set(v___x_4910_, 0, lean_box(0));
lean_closure_set(v___x_4910_, 1, v_ref_4897_);
lean_closure_set(v___x_4910_, 2, v_pats_4898_);
lean_closure_set(v___x_4910_, 3, v_ty_x3f_4899_);
lean_closure_set(v___x_4910_, 4, v_cont_4901_);
lean_closure_set(v___x_4910_, 5, v___x_4909_);
lean_closure_set(v___x_4910_, 6, v_g_4894_);
lean_closure_set(v___x_4910_, 7, v_fs_4895_);
lean_closure_set(v___x_4910_, 8, v_clears_4896_);
lean_closure_set(v___x_4910_, 9, v_a_4900_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore_spec__7___redArg(v_g_4894_, v___x_4910_, v_a_4902_, v_a_4903_, v_a_4904_, v_a_4905_, v_a_4906_, v_a_4907_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg(lean_object* v_g_4913_, lean_object* v_fs_4914_, lean_object* v_clears_4915_, lean_object* v_a_4916_, lean_object* v_ref_4917_, lean_object* v_pat_4918_, lean_object* v_ty_x3f_4919_, lean_object* v_cont_4920_, lean_object* v_a_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_, lean_object* v_a_4926_){
_start:
{
lean_object* v___y_4929_; lean_object* v___y_4930_; lean_object* v___y_4931_; lean_object* v___y_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___x_4942_; uint8_t v___x_4943_; 
v___x_4942_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0___closed__1));
lean_inc(v_pat_4918_);
v___x_4943_ = l_Lean_Syntax_isOfKind(v_pat_4918_, v___x_4942_);
if (v___x_4943_ == 0)
{
lean_object* v___x_4944_; uint8_t v___x_4945_; 
lean_dec(v_ref_4917_);
v___x_4944_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_expandRIntroPat___closed__1));
lean_inc(v_pat_4918_);
v___x_4945_ = l_Lean_Syntax_isOfKind(v_pat_4918_, v___x_4944_);
if (v___x_4945_ == 0)
{
lean_dec_ref(v_cont_4920_);
lean_dec(v_ty_x3f_4919_);
lean_dec(v_pat_4918_);
lean_dec(v_a_4916_);
lean_dec_ref(v_clears_4915_);
lean_dec(v_fs_4914_);
lean_dec(v_g_4913_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg();
}
else
{
lean_object* v___x_4948_; lean_object* v___x_4949_; lean_object* v_ty_x3f_x27_4951_; lean_object* v___y_4952_; lean_object* v___y_4953_; lean_object* v___y_4954_; lean_object* v___y_4955_; lean_object* v___y_4956_; lean_object* v___y_4957_; lean_object* v___x_4962_; lean_object* v___x_4963_; uint8_t v___x_4964_; 
v___x_4948_ = lean_unsigned_to_nat(1u);
v___x_4949_ = l_Lean_Syntax_getArg(v_pat_4918_, v___x_4948_);
v___x_4962_ = lean_unsigned_to_nat(2u);
v___x_4963_ = l_Lean_Syntax_getArg(v_pat_4918_, v___x_4962_);
v___x_4964_ = l_Lean_Syntax_isNone(v___x_4963_);
if (v___x_4964_ == 0)
{
uint8_t v___x_4965_; 
lean_inc(v___x_4963_);
v___x_4965_ = l_Lean_Syntax_matchesNull(v___x_4963_, v___x_4962_);
if (v___x_4965_ == 0)
{
lean_dec(v___x_4963_);
lean_dec(v___x_4949_);
lean_dec_ref(v_cont_4920_);
lean_dec(v_ty_x3f_4919_);
lean_dec(v_pat_4918_);
lean_dec(v_a_4916_);
lean_dec_ref(v_clears_4915_);
lean_dec(v_fs_4914_);
lean_dec(v_g_4913_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg();
}
else
{
lean_object* v_ty_x3f_x27_4968_; lean_object* v___x_4969_; 
v_ty_x3f_x27_4968_ = l_Lean_Syntax_getArg(v___x_4963_, v___x_4948_);
lean_dec(v___x_4963_);
v___x_4969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4969_, 0, v_ty_x3f_x27_4968_);
v_ty_x3f_x27_4951_ = v___x_4969_;
v___y_4952_ = v_a_4921_;
v___y_4953_ = v_a_4922_;
v___y_4954_ = v_a_4923_;
v___y_4955_ = v_a_4924_;
v___y_4956_ = v_a_4925_;
v___y_4957_ = v_a_4926_;
goto v___jp_4950_;
}
}
else
{
lean_object* v___x_4970_; 
lean_dec(v___x_4963_);
v___x_4970_ = lean_box(0);
v_ty_x3f_x27_4951_ = v___x_4970_;
v___y_4952_ = v_a_4921_;
v___y_4953_ = v_a_4922_;
v___y_4954_ = v_a_4923_;
v___y_4955_ = v_a_4924_;
v___y_4956_ = v_a_4925_;
v___y_4957_ = v_a_4926_;
goto v___jp_4950_;
}
v___jp_4950_:
{
lean_object* v_pats_4958_; lean_object* v___x_4959_; uint8_t v___x_4960_; 
v_pats_4958_ = l_Lean_Syntax_getArgs(v___x_4949_);
lean_dec(v___x_4949_);
v___x_4959_ = lean_array_get_size(v_pats_4958_);
v___x_4960_ = lean_nat_dec_eq(v___x_4959_, v___x_4948_);
if (v___x_4960_ == 0)
{
lean_object* v___x_4961_; 
lean_dec(v_pat_4918_);
v___x_4961_ = lean_box(0);
v___y_4929_ = v___y_4957_;
v___y_4930_ = v___y_4954_;
v___y_4931_ = v___y_4955_;
v___y_4932_ = v_pats_4958_;
v___y_4933_ = v___y_4952_;
v___y_4934_ = v_ty_x3f_x27_4951_;
v___y_4935_ = v___y_4956_;
v___y_4936_ = v___y_4953_;
v___y_4937_ = v___x_4961_;
goto v___jp_4928_;
}
else
{
v___y_4929_ = v___y_4957_;
v___y_4930_ = v___y_4954_;
v___y_4931_ = v___y_4955_;
v___y_4932_ = v_pats_4958_;
v___y_4933_ = v___y_4952_;
v___y_4934_ = v_ty_x3f_x27_4951_;
v___y_4935_ = v___y_4956_;
v___y_4936_ = v___y_4953_;
v___y_4937_ = v_pat_4918_;
goto v___jp_4928_;
}
}
}
}
else
{
lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___y_4973_; uint8_t v___y_4974_; 
v___x_4971_ = lean_unsigned_to_nat(0u);
v___x_4972_ = l_Lean_Syntax_getArg(v_pat_4918_, v___x_4971_);
lean_dec(v_pat_4918_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v___x_4972_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_);
v___y_4973_ = _res.v0;
v___y_4974_ = _res.v1;
}
if (v___y_4974_ == 0)
{
lean_object* v___x_4975_; lean_object* v___y_4977_; lean_object* v___y_4978_; lean_object* v___y_4997_; lean_object* v_ref_5001_; 
v___x_4975_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f(v_ref_4917_, v___y_4973_, v_ty_x3f_4919_);
lean_dec(v_ty_x3f_4919_);
v_ref_5001_ = lean_ctor_get(v___x_4975_, 0);
lean_inc(v_ref_5001_);
v___y_4997_ = v_ref_5001_;
goto v___jp_4996_;
v___jp_4976_:
{
lean_object* v_toCold_4979_; lean_object* v_currRecDepth_4980_; lean_object* v_ref_4981_; uint16_t v_optionFlags_4982_; uint8_t v_suppressElabErrors_4983_; uint8_t v_checkDeprecated_4984_; uint8_t v_isRecordingDeps_4985_; lean_object* v_ref_4986_; lean_object* v___x_4987_; lean_object* v___y_4988_; uint8_t v___y_4989_; 
v_toCold_4979_ = lean_ctor_get(v_a_4925_, 0);
v_currRecDepth_4980_ = lean_ctor_get(v_a_4925_, 1);
v_ref_4981_ = lean_ctor_get(v_a_4925_, 2);
v_optionFlags_4982_ = lean_ctor_get_uint16(v_a_4925_, sizeof(void*)*3);
v_suppressElabErrors_4983_ = lean_ctor_get_uint8(v_a_4925_, sizeof(void*)*3 + 2);
v_checkDeprecated_4984_ = lean_ctor_get_uint8(v_a_4925_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4985_ = lean_ctor_get_uint8(v_a_4925_, sizeof(void*)*3 + 4);
v_ref_4986_ = l_Lean_replaceRef(v___y_4977_, v_ref_4981_);
lean_dec(v___y_4977_);
lean_inc(v_currRecDepth_4980_);
lean_inc_ref(v_toCold_4979_);
v___x_4987_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4987_, 0, v_toCold_4979_);
lean_ctor_set(v___x_4987_, 1, v_currRecDepth_4980_);
lean_ctor_set(v___x_4987_, 2, v_ref_4986_);
lean_ctor_set_uint16(v___x_4987_, sizeof(void*)*3, v_optionFlags_4982_);
lean_ctor_set_uint8(v___x_4987_, sizeof(void*)*3 + 2, v_suppressElabErrors_4983_);
lean_ctor_set_uint8(v___x_4987_, sizeof(void*)*3 + 3, v_checkDeprecated_4984_);
lean_ctor_set_uint8(v___x_4987_, sizeof(void*)*3 + 4, v_isRecordingDeps_4985_);
{
struct lean_results_1 _res = l_Lean_MVarId_intro(v_g_4913_, v___y_4978_, v_a_4923_, v_a_4924_, v___x_4987_, v_a_4926_);
v___y_4988_ = _res.v0;
v___y_4989_ = _res.v1;
}
lean_dec_ref_known(v___x_4987_, 3);
if (v___y_4989_ == 0)
{
lean_object* v_fst_4990_; lean_object* v_snd_4991_; lean_object* v___x_4992_; lean_object* v___y_4993_; uint8_t v___y_4994_; 
v_fst_4990_ = lean_ctor_get(v___y_4988_, 0);
lean_inc(v_fst_4990_);
v_snd_4991_ = lean_ctor_get(v___y_4988_, 1);
lean_inc(v_snd_4991_);
lean_dec(v___y_4988_);
v___x_4992_ = l_Lean_Expr_fvar___override(v_fst_4990_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rcasesCore___redArg(v_snd_4991_, v_fs_4914_, v_clears_4915_, v___x_4992_, v_a_4916_, v___x_4975_, v_cont_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_);
v___y_4993_ = _res.v0;
v___y_4994_ = _res.v1;
}
lean_dec_ref(v___x_4992_);
struct lean_results_1 _res = {v___y_4993_, v___y_4994_};
return _res;
}
else
{
uint8_t v_tag_4995_; 
lean_dec_ref(v___x_4975_);
lean_dec_ref(v_cont_4920_);
lean_dec(v_a_4916_);
lean_dec_ref(v_clears_4915_);
lean_dec(v_fs_4914_);
v_tag_4995_ = 1;
struct lean_results_1 _res = {v___y_4988_, v_tag_4995_};
return _res;
}
}
v___jp_4996_:
{
lean_object* v___x_4998_; 
v___x_4998_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_name_x3f(v___x_4975_);
if (!lean_is_scalar(v___x_4998_))
{
lean_object* v_val_5000_; 
v_val_5000_ = lean_ctor_get(v___x_4998_, 0);
lean_inc(v_val_5000_);
lean_dec_ref_known(v___x_4998_, 1);
v___y_4977_ = v___y_4997_;
v___y_4978_ = v_val_5000_;
goto v___jp_4976_;
}
else
{
lean_object* v___x_4999_; 
v___x_4999_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
v___y_4977_ = v___y_4997_;
v___y_4978_ = v___x_4999_;
goto v___jp_4976_;
}
}
}
else
{
uint8_t v_tag_5002_; 
lean_dec_ref(v_cont_4920_);
lean_dec(v_ty_x3f_4919_);
lean_dec(v_ref_4917_);
lean_dec(v_a_4916_);
lean_dec_ref(v_clears_4915_);
lean_dec(v_fs_4914_);
lean_dec(v_g_4913_);
v_tag_5002_ = 1;
struct lean_results_1 _res = {v___y_4973_, v_tag_5002_};
return _res;
}
}
v___jp_4928_:
{
if (!lean_is_scalar(v___y_4934_))
{
lean_dec(v_ty_x3f_4919_);
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(v_g_4913_, v_fs_4914_, v_clears_4915_, v___y_4937_, v___y_4932_, v___y_4934_, v_a_4916_, v_cont_4920_, v___y_4933_, v___y_4936_, v___y_4930_, v___y_4931_, v___y_4935_, v___y_4929_);
}
else
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(v_g_4913_, v_fs_4914_, v_clears_4915_, v___y_4937_, v___y_4932_, v_ty_x3f_4919_, v_a_4916_, v_cont_4920_, v___y_4933_, v___y_4936_, v___y_4930_, v___y_4931_, v___y_4935_, v___y_4929_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg(lean_object* v_ref_5003_, lean_object* v_pats_5004_, lean_object* v_ty_x3f_5005_, lean_object* v_cont_5006_, lean_object* v_i_5007_, lean_object* v_g_5008_, lean_object* v_fs_5009_, lean_object* v_clears_5010_, lean_object* v_a_5011_, lean_object* v_a_5012_, lean_object* v_a_5013_, lean_object* v_a_5014_, lean_object* v_a_5015_, lean_object* v_a_5016_, lean_object* v_a_5017_){
_start:
{
lean_object* v___x_5019_; uint8_t v___x_5020_; 
v___x_5019_ = lean_array_get_size(v_pats_5004_);
v___x_5020_ = lean_nat_dec_lt(v_i_5007_, v___x_5019_);
if (v___x_5020_ == 0)
{
lean_object* v___x_5021_; 
lean_dec(v_ty_x3f_5005_);
lean_dec_ref(v_pats_5004_);
lean_dec(v_ref_5003_);
lean_inc(v_a_5017_);
lean_inc_ref(v_a_5016_);
lean_inc(v_a_5015_);
lean_inc_ref(v_a_5014_);
lean_inc(v_a_5013_);
lean_inc_ref(v_a_5012_);
v___x_5021_ = lean_apply_11(v_cont_5006_, v_g_5008_, v_fs_5009_, v_clears_5010_, v_a_5011_, v_a_5012_, v_a_5013_, v_a_5014_, v_a_5015_, v_a_5016_, v_a_5017_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5021_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5021_);
lean_dec_ref(v___x_5021_);
return _res;
}
else
{
lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; 
v___x_5022_ = lean_array_fget(v_pats_5004_, v_i_5007_);
v___x_5023_ = lean_unsigned_to_nat(1u);
v___x_5024_ = lean_nat_add(v_i_5007_, v___x_5023_);
lean_inc(v_ty_x3f_5005_);
lean_inc(v_ref_5003_);
v___x_5025_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg___boxed), 16, 5);
lean_closure_set(v___x_5025_, 0, v_ref_5003_);
lean_closure_set(v___x_5025_, 1, v_pats_5004_);
lean_closure_set(v___x_5025_, 2, v_ty_x3f_5005_);
lean_closure_set(v___x_5025_, 3, v_cont_5006_);
lean_closure_set(v___x_5025_, 4, v___x_5024_);
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg(v_g_5008_, v_fs_5009_, v_clears_5010_, v_a_5011_, v_ref_5003_, v___x_5022_, v_ty_x3f_5005_, v___x_5025_, v_a_5012_, v_a_5013_, v_a_5014_, v_a_5015_, v_a_5016_, v_a_5017_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop(lean_object* v_00_u03b1_5028_, lean_object* v_ref_5029_, lean_object* v_pats_5030_, lean_object* v_ty_x3f_5031_, lean_object* v_cont_5032_, lean_object* v_i_5033_, lean_object* v_g_5034_, lean_object* v_fs_5035_, lean_object* v_clears_5036_, lean_object* v_a_5037_, lean_object* v_a_5038_, lean_object* v_a_5039_, lean_object* v_a_5040_, lean_object* v_a_5041_, lean_object* v_a_5042_, lean_object* v_a_5043_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue_loop___redArg(v_ref_5029_, v_pats_5030_, v_ty_x3f_5031_, v_cont_5032_, v_i_5033_, v_g_5034_, v_fs_5035_, v_clears_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg___boxed(lean_object* v_g_5047_, lean_object* v_fs_5048_, lean_object* v_clears_5049_, lean_object* v_ref_5050_, lean_object* v_pats_5051_, lean_object* v_ty_x3f_5052_, lean_object* v_a_5053_, lean_object* v_cont_5054_, lean_object* v_a_5055_, lean_object* v_a_5056_, lean_object* v_a_5057_, lean_object* v_a_5058_, lean_object* v_a_5059_, lean_object* v_a_5060_, lean_object* v_a_5061_){
_start:
{
lean_object* v_res_5062_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(v_g_5047_, v_fs_5048_, v_clears_5049_, v_ref_5050_, v_pats_5051_, v_ty_x3f_5052_, v_a_5053_, v_cont_5054_, v_a_5055_, v_a_5056_, v_a_5057_, v_a_5058_, v_a_5059_, v_a_5060_);
v_res_5062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5062_, 0, _res.v0);
}
lean_dec(v_a_5060_);
lean_dec_ref(v_a_5059_);
lean_dec(v_a_5058_);
lean_dec_ref(v_a_5057_);
lean_dec(v_a_5056_);
lean_dec_ref(v_a_5055_);
return v_res_5062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg___boxed(lean_object* v_g_5063_, lean_object* v_fs_5064_, lean_object* v_clears_5065_, lean_object* v_a_5066_, lean_object* v_ref_5067_, lean_object* v_pat_5068_, lean_object* v_ty_x3f_5069_, lean_object* v_cont_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_, lean_object* v_a_5077_){
_start:
{
lean_object* v_res_5078_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg(v_g_5063_, v_fs_5064_, v_clears_5065_, v_a_5066_, v_ref_5067_, v_pat_5068_, v_ty_x3f_5069_, v_cont_5070_, v_a_5071_, v_a_5072_, v_a_5073_, v_a_5074_, v_a_5075_, v_a_5076_);
v_res_5078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5078_, 0, _res.v0);
}
lean_dec(v_a_5076_);
lean_dec_ref(v_a_5075_);
lean_dec(v_a_5074_);
lean_dec_ref(v_a_5073_);
lean_dec(v_a_5072_);
lean_dec_ref(v_a_5071_);
return v_res_5078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1(lean_object* v_00_u03b1_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1___boxed(lean_object* v_00_u03b1_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___y_5092_, lean_object* v___y_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_, lean_object* v___y_5096_){
_start:
{
lean_object* v_res_5097_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore_spec__1(v_00_u03b1_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_, v___y_5094_, v___y_5095_);
v_res_5097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5097_, 0, _res.v0);
}
lean_dec(v___y_5095_);
lean_dec_ref(v___y_5094_);
lean_dec(v___y_5093_);
lean_dec_ref(v___y_5092_);
lean_dec(v___y_5091_);
lean_dec_ref(v___y_5090_);
return v_res_5097_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore(lean_object* v_00_u03b1_5098_, lean_object* v_g_5099_, lean_object* v_fs_5100_, lean_object* v_clears_5101_, lean_object* v_a_5102_, lean_object* v_ref_5103_, lean_object* v_pat_5104_, lean_object* v_ty_x3f_5105_, lean_object* v_cont_5106_, lean_object* v_a_5107_, lean_object* v_a_5108_, lean_object* v_a_5109_, lean_object* v_a_5110_, lean_object* v_a_5111_, lean_object* v_a_5112_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___redArg(v_g_5099_, v_fs_5100_, v_clears_5101_, v_a_5102_, v_ref_5103_, v_pat_5104_, v_ty_x3f_5105_, v_cont_5106_, v_a_5107_, v_a_5108_, v_a_5109_, v_a_5110_, v_a_5111_, v_a_5112_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore___boxed(lean_object* v_00_u03b1_5116_, lean_object* v_g_5117_, lean_object* v_fs_5118_, lean_object* v_clears_5119_, lean_object* v_a_5120_, lean_object* v_ref_5121_, lean_object* v_pat_5122_, lean_object* v_ty_x3f_5123_, lean_object* v_cont_5124_, lean_object* v_a_5125_, lean_object* v_a_5126_, lean_object* v_a_5127_, lean_object* v_a_5128_, lean_object* v_a_5129_, lean_object* v_a_5130_, lean_object* v_a_5131_){
_start:
{
lean_object* v_res_5132_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroCore(v_00_u03b1_5116_, v_g_5117_, v_fs_5118_, v_clears_5119_, v_a_5120_, v_ref_5121_, v_pat_5122_, v_ty_x3f_5123_, v_cont_5124_, v_a_5125_, v_a_5126_, v_a_5127_, v_a_5128_, v_a_5129_, v_a_5130_);
v_res_5132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5132_, 0, _res.v0);
}
lean_dec(v_a_5130_);
lean_dec_ref(v_a_5129_);
lean_dec(v_a_5128_);
lean_dec_ref(v_a_5127_);
lean_dec(v_a_5126_);
lean_dec_ref(v_a_5125_);
return v_res_5132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue(lean_object* v_00_u03b1_5133_, lean_object* v_g_5134_, lean_object* v_fs_5135_, lean_object* v_clears_5136_, lean_object* v_ref_5137_, lean_object* v_pats_5138_, lean_object* v_ty_x3f_5139_, lean_object* v_a_5140_, lean_object* v_cont_5141_, lean_object* v_a_5142_, lean_object* v_a_5143_, lean_object* v_a_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_, lean_object* v_a_5147_){
_start:
{
return l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(v_g_5134_, v_fs_5135_, v_clears_5136_, v_ref_5137_, v_pats_5138_, v_ty_x3f_5139_, v_a_5140_, v_cont_5141_, v_a_5142_, v_a_5143_, v_a_5144_, v_a_5145_, v_a_5146_, v_a_5147_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___boxed(lean_object* v_00_u03b1_5151_, lean_object* v_g_5152_, lean_object* v_fs_5153_, lean_object* v_clears_5154_, lean_object* v_ref_5155_, lean_object* v_pats_5156_, lean_object* v_ty_x3f_5157_, lean_object* v_a_5158_, lean_object* v_cont_5159_, lean_object* v_a_5160_, lean_object* v_a_5161_, lean_object* v_a_5162_, lean_object* v_a_5163_, lean_object* v_a_5164_, lean_object* v_a_5165_, lean_object* v_a_5166_){
_start:
{
lean_object* v_res_5167_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue(v_00_u03b1_5151_, v_g_5152_, v_fs_5153_, v_clears_5154_, v_ref_5155_, v_pats_5156_, v_ty_x3f_5157_, v_a_5158_, v_cont_5159_, v_a_5160_, v_a_5161_, v_a_5162_, v_a_5163_, v_a_5164_, v_a_5165_);
v_res_5167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5167_, 0, _res.v0);
}
lean_dec(v_a_5165_);
lean_dec_ref(v_a_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_a_5162_);
lean_dec(v_a_5161_);
lean_dec_ref(v_a_5160_);
return v_res_5167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rintro___lam__0(lean_object* v_g_5168_, lean_object* v___x_5169_, lean_object* v___x_5170_, lean_object* v___x_5171_, lean_object* v_pats_5172_, lean_object* v_ty_x3f_5173_, lean_object* v___x_5174_, lean_object* v___x_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_, lean_object* v___y_5179_, lean_object* v___y_5180_, lean_object* v___y_5181_){
_start:
{
lean_object* v___y_5183_; uint8_t v___y_5184_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_rintroContinue___redArg(v_g_5168_, v___x_5169_, v___x_5170_, v___x_5171_, v_pats_5172_, v_ty_x3f_5173_, v___x_5174_, v___x_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_, v___y_5181_);
v___y_5183_ = _res.v0;
v___y_5184_ = _res.v1;
}
if (v___y_5184_ == 0)
{
lean_object* v___x_5185_; uint8_t v_tag_5186_; 
v___x_5185_ = lean_array_to_list(v___y_5183_);
v_tag_5186_ = 0;
struct lean_results_1 _res = {v___x_5185_, v_tag_5186_};
return _res;
}
else
{
uint8_t v_tag_5187_; 
v_tag_5187_ = 1;
struct lean_results_1 _res = {v___y_5183_, v_tag_5187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rintro___lam__0___boxed(lean_object* v_g_5188_, lean_object* v___x_5189_, lean_object* v___x_5190_, lean_object* v___x_5191_, lean_object* v_pats_5192_, lean_object* v_ty_x3f_5193_, lean_object* v___x_5194_, lean_object* v___x_5195_, lean_object* v___y_5196_, lean_object* v___y_5197_, lean_object* v___y_5198_, lean_object* v___y_5199_, lean_object* v___y_5200_, lean_object* v___y_5201_, lean_object* v___y_5202_){
_start:
{
lean_object* v_res_5203_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rintro___lam__0(v_g_5188_, v___x_5189_, v___x_5190_, v___x_5191_, v_pats_5192_, v_ty_x3f_5193_, v___x_5194_, v___x_5195_, v___y_5196_, v___y_5197_, v___y_5198_, v___y_5199_, v___y_5200_, v___y_5201_);
v_res_5203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5203_, 0, _res.v0);
}
lean_dec(v___y_5201_);
lean_dec_ref(v___y_5200_);
lean_dec(v___y_5199_);
lean_dec_ref(v___y_5198_);
lean_dec(v___y_5197_);
lean_dec_ref(v___y_5196_);
return v_res_5203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_RCases_rintro(lean_object* v_pats_5204_, lean_object* v_ty_x3f_5205_, lean_object* v_g_5206_, lean_object* v_a_5207_, lean_object* v_a_5208_, lean_object* v_a_5209_, lean_object* v_a_5210_, lean_object* v_a_5211_, lean_object* v_a_5212_){
_start:
{
lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___f_5218_; uint8_t v___x_5219_; 
v___x_5214_ = lean_box(0);
v___x_5215_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__0));
v___x_5216_ = lean_box(0);
v___x_5217_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone___lam__0___closed__1));
v___f_5218_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_RCases_rintro___lam__0___boxed), 15, 8);
lean_closure_set(v___f_5218_, 0, v_g_5206_);
lean_closure_set(v___f_5218_, 1, v___x_5214_);
lean_closure_set(v___f_5218_, 2, v___x_5215_);
lean_closure_set(v___f_5218_, 3, v___x_5216_);
lean_closure_set(v___f_5218_, 4, v_pats_5204_);
lean_closure_set(v___f_5218_, 5, v_ty_x3f_5205_);
lean_closure_set(v___f_5218_, 6, v___x_5215_);
lean_closure_set(v___f_5218_, 7, v___x_5217_);
v___x_5219_ = 1;
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___f_5218_, v___x_5219_, v_a_5207_, v_a_5208_, v_a_5209_, v_a_5210_, v_a_5211_, v_a_5212_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_RCases_rintro___boxed(lean_object* v_pats_5222_, lean_object* v_ty_x3f_5223_, lean_object* v_g_5224_, lean_object* v_a_5225_, lean_object* v_a_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_, lean_object* v_a_5229_, lean_object* v_a_5230_, lean_object* v_a_5231_){
_start:
{
lean_object* v_res_5232_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rintro(v_pats_5222_, v_ty_x3f_5223_, v_g_5224_, v_a_5225_, v_a_5226_, v_a_5227_, v_a_5228_, v_a_5229_, v_a_5230_);
v_res_5232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5232_, 0, _res.v0);
}
lean_dec(v_a_5230_);
lean_dec_ref(v_a_5229_);
lean_dec(v_a_5228_);
lean_dec_ref(v_a_5227_);
lean_dec(v_a_5226_);
lean_dec_ref(v_a_5225_);
return v_res_5232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg(){
_start:
{
lean_object* v___x_5234_; uint8_t v_tag_5235_; 
v___x_5234_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse_spec__0___redArg___closed__0);
v_tag_5235_ = 1;
struct lean_results_1 _res = {v___x_5234_, v_tag_5235_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg___boxed(lean_object* v___y_5236_){
_start:
{
lean_object* v_res_5237_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
v_res_5237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5237_, 0, _res.v0);
}
return v_res_5237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0(lean_object* v_00_u03b1_5238_, lean_object* v___y_5239_, lean_object* v___y_5240_, lean_object* v___y_5241_, lean_object* v___y_5242_, lean_object* v___y_5243_, lean_object* v___y_5244_, lean_object* v___y_5245_, lean_object* v___y_5246_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___boxed(lean_object* v_00_u03b1_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_, lean_object* v___y_5257_, lean_object* v___y_5258_, lean_object* v___y_5259_){
_start:
{
lean_object* v_res_5260_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0(v_00_u03b1_5250_, v___y_5251_, v___y_5252_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_, v___y_5257_, v___y_5258_);
v_res_5260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5260_, 0, _res.v0);
}
lean_dec(v___y_5258_);
lean_dec_ref(v___y_5257_);
lean_dec(v___y_5256_);
lean_dec_ref(v___y_5255_);
lean_dec(v___y_5254_);
lean_dec_ref(v___y_5253_);
lean_dec(v___y_5252_);
lean_dec_ref(v___y_5251_);
return v_res_5260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0(lean_object* v_x_5261_, lean_object* v___y_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_){
_start:
{
lean_object* v___x_5271_; 
lean_inc(v___y_5265_);
lean_inc_ref(v___y_5264_);
lean_inc(v___y_5263_);
lean_inc_ref(v___y_5262_);
v___x_5271_ = lean_apply_9(v_x_5261_, v___y_5262_, v___y_5263_, v___y_5264_, v___y_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5271_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5271_);
lean_dec_ref(v___x_5271_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0___boxed(lean_object* v_x_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_, lean_object* v___y_5280_, lean_object* v___y_5281_){
_start:
{
lean_object* v_res_5282_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0(v_x_5272_, v___y_5273_, v___y_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_, v___y_5279_, v___y_5280_);
v_res_5282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5282_, 0, _res.v0);
}
lean_dec(v___y_5276_);
lean_dec_ref(v___y_5275_);
lean_dec(v___y_5274_);
lean_dec_ref(v___y_5273_);
return v_res_5282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(lean_object* v_mvarId_5283_, lean_object* v_x_5284_, lean_object* v___y_5285_, lean_object* v___y_5286_, lean_object* v___y_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_, lean_object* v___y_5292_){
_start:
{
lean_object* v___f_5294_; lean_object* v___y_5295_; uint8_t v___y_5296_; 
lean_inc(v___y_5288_);
lean_inc_ref(v___y_5287_);
lean_inc(v___y_5286_);
lean_inc_ref(v___y_5285_);
v___f_5294_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_5294_, 0, v_x_5284_);
lean_closure_set(v___f_5294_, 1, v___y_5285_);
lean_closure_set(v___f_5294_, 2, v___y_5286_);
lean_closure_set(v___f_5294_, 3, v___y_5287_);
lean_closure_set(v___f_5294_, 4, v___y_5288_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_5283_, v___f_5294_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_);
v___y_5295_ = _res.v0;
v___y_5296_ = _res.v1;
}
if (v___y_5296_ == 0)
{
struct lean_results_1 _res = {v___y_5295_, v___y_5296_};
return _res;
}
else
{
uint8_t v_tag_5297_; 
v_tag_5297_ = 1;
struct lean_results_1 _res = {v___y_5295_, v_tag_5297_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg___boxed(lean_object* v_mvarId_5298_, lean_object* v_x_5299_, lean_object* v___y_5300_, lean_object* v___y_5301_, lean_object* v___y_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_){
_start:
{
lean_object* v_res_5309_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v_mvarId_5298_, v_x_5299_, v___y_5300_, v___y_5301_, v___y_5302_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_);
v_res_5309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5309_, 0, _res.v0);
}
lean_dec(v___y_5307_);
lean_dec_ref(v___y_5306_);
lean_dec(v___y_5305_);
lean_dec_ref(v___y_5304_);
lean_dec(v___y_5303_);
lean_dec_ref(v___y_5302_);
lean_dec(v___y_5301_);
lean_dec_ref(v___y_5300_);
return v_res_5309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2(lean_object* v_00_u03b1_5310_, lean_object* v_mvarId_5311_, lean_object* v_x_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_, lean_object* v___y_5318_, lean_object* v___y_5319_, lean_object* v___y_5320_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v_mvarId_5311_, v_x_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_, v___y_5317_, v___y_5318_, v___y_5319_, v___y_5320_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___boxed(lean_object* v_00_u03b1_5324_, lean_object* v_mvarId_5325_, lean_object* v_x_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_){
_start:
{
lean_object* v_res_5336_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2(v_00_u03b1_5324_, v_mvarId_5325_, v_x_5326_, v___y_5327_, v___y_5328_, v___y_5329_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_, v___y_5334_);
v_res_5336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5336_, 0, _res.v0);
}
lean_dec(v___y_5334_);
lean_dec_ref(v___y_5333_);
lean_dec(v___y_5332_);
lean_dec_ref(v___y_5331_);
lean_dec(v___y_5330_);
lean_dec_ref(v___y_5329_);
lean_dec(v___y_5328_);
lean_dec_ref(v___y_5327_);
return v_res_5336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0(lean_object* v_a_5337_, lean_object* v_pat_5338_, lean_object* v_a_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_, lean_object* v___y_5345_, lean_object* v___y_5346_, lean_object* v___y_5347_){
_start:
{
lean_object* v___y_5349_; uint8_t v___y_5350_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rcases(v_a_5337_, v_pat_5338_, v_a_5339_, v___y_5342_, v___y_5343_, v___y_5344_, v___y_5345_, v___y_5346_, v___y_5347_);
v___y_5349_ = _res.v0;
v___y_5350_ = _res.v1;
}
if (v___y_5350_ == 0)
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___y_5349_, v___y_5341_, v___y_5344_, v___y_5345_, v___y_5346_, v___y_5347_);
}
else
{
uint8_t v_tag_5353_; 
v_tag_5353_ = 1;
struct lean_results_1 _res = {v___y_5349_, v_tag_5353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0___boxed(lean_object* v_a_5354_, lean_object* v_pat_5355_, lean_object* v_a_5356_, lean_object* v___y_5357_, lean_object* v___y_5358_, lean_object* v___y_5359_, lean_object* v___y_5360_, lean_object* v___y_5361_, lean_object* v___y_5362_, lean_object* v___y_5363_, lean_object* v___y_5364_, lean_object* v___y_5365_){
_start:
{
lean_object* v_res_5366_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0(v_a_5354_, v_pat_5355_, v_a_5356_, v___y_5357_, v___y_5358_, v___y_5359_, v___y_5360_, v___y_5361_, v___y_5362_, v___y_5363_, v___y_5364_);
v_res_5366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5366_, 0, _res.v0);
}
lean_dec(v___y_5364_);
lean_dec_ref(v___y_5363_);
lean_dec(v___y_5362_);
lean_dec_ref(v___y_5361_);
lean_dec(v___y_5360_);
lean_dec_ref(v___y_5359_);
lean_dec(v___y_5358_);
lean_dec_ref(v___y_5357_);
return v_res_5366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg(size_t v_sz_5367_, size_t v_i_5368_, lean_object* v_bs_5369_, lean_object* v___y_5370_, lean_object* v___y_5371_, lean_object* v___y_5372_){
_start:
{
uint8_t v___x_5374_; 
v___x_5374_ = lean_usize_dec_lt(v_i_5368_, v_sz_5367_);
if (v___x_5374_ == 0)
{
uint8_t v_tag_5375_; 
v_tag_5375_ = 0;
struct lean_results_1 _res = {v_bs_5369_, v_tag_5375_};
return _res;
}
else
{
lean_object* v_v_5376_; lean_object* v___x_5377_; lean_object* v_bs_x27_5378_; lean_object* v___y_5379_; uint8_t v___y_5380_; 
v_v_5376_ = lean_array_uget(v_bs_5369_, v_i_5368_);
v___x_5377_ = lean_unsigned_to_nat(0u);
v_bs_x27_5378_ = lean_array_uset(v_bs_5369_, v_i_5368_, v___x_5377_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkTargetView___redArg(v_v_5376_, v___y_5370_, v___y_5371_, v___y_5372_);
v___y_5379_ = _res.v0;
v___y_5380_ = _res.v1;
}
if (v___y_5380_ == 0)
{
lean_object* v_hIdent_x3f_5381_; lean_object* v_term_5382_; lean_object* v___x_5384_; uint8_t v_isShared_5385_; uint8_t v_isSharedCheck_5394_; 
v_hIdent_x3f_5381_ = lean_ctor_get(v___y_5379_, 0);
v_term_5382_ = lean_ctor_get(v___y_5379_, 1);
v_isSharedCheck_5394_ = !lean_is_exclusive(v___y_5379_);
if (v_isSharedCheck_5394_ == 0)
{
v___x_5384_ = v___y_5379_;
v_isShared_5385_ = v_isSharedCheck_5394_;
goto v_resetjp_5383_;
}
else
{
lean_inc(v_term_5382_);
lean_inc(v_hIdent_x3f_5381_);
lean_dec(v___y_5379_);
v___x_5384_ = lean_box(0);
v_isShared_5385_ = v_isSharedCheck_5394_;
goto v_resetjp_5383_;
}
v_resetjp_5383_:
{
lean_object* v___x_5387_; 
if (v_isShared_5385_ == 0)
{
v___x_5387_ = v___x_5384_;
goto v_reusejp_5386_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v_hIdent_x3f_5381_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v_term_5382_);
v___x_5387_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5386_;
}
v_reusejp_5386_:
{
size_t v___x_5388_; size_t v___x_5389_; lean_object* v___x_5390_; 
v___x_5388_ = ((size_t)1ULL);
v___x_5389_ = lean_usize_add(v_i_5368_, v___x_5388_);
v___x_5390_ = lean_array_uset(v_bs_x27_5378_, v_i_5368_, v___x_5387_);
v_i_5368_ = v___x_5389_;
v_bs_5369_ = v___x_5390_;
goto _start;
}
}
}
else
{
uint8_t v_tag_5395_; 
lean_dec_ref(v_bs_x27_5378_);
v_tag_5395_ = 1;
struct lean_results_1 _res = {v___y_5379_, v_tag_5395_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg___boxed(lean_object* v_sz_5396_, lean_object* v_i_5397_, lean_object* v_bs_5398_, lean_object* v___y_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_){
_start:
{
size_t v_sz_boxed_5403_; size_t v_i_boxed_5404_; lean_object* v_res_5405_; 
v_sz_boxed_5403_ = lean_unbox_usize(v_sz_5396_);
lean_dec(v_sz_5396_);
v_i_boxed_5404_ = lean_unbox_usize(v_i_5397_);
lean_dec(v_i_5397_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg(v_sz_boxed_5403_, v_i_boxed_5404_, v_bs_5398_, v___y_5399_, v___y_5400_, v___y_5401_);
v_res_5405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5405_, 0, _res.v0);
}
lean_dec(v___y_5401_);
lean_dec_ref(v___y_5400_);
lean_dec_ref(v___y_5399_);
return v_res_5405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases(lean_object* v_stx_5412_, lean_object* v_a_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_){
_start:
{
lean_object* v___y_5423_; lean_object* v_pat_5424_; lean_object* v___y_5425_; lean_object* v___y_5426_; lean_object* v___y_5427_; lean_object* v___y_5428_; lean_object* v___y_5429_; lean_object* v___y_5430_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___x_5445_; uint8_t v___x_5446_; 
v___x_5445_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1));
lean_inc(v_stx_5412_);
v___x_5446_ = l_Lean_Syntax_isOfKind(v_stx_5412_, v___x_5445_);
if (v___x_5446_ == 0)
{
lean_dec(v_stx_5412_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; uint8_t v___x_5453_; 
v___x_5449_ = lean_unsigned_to_nat(1u);
v___x_5450_ = l_Lean_Syntax_getArg(v_stx_5412_, v___x_5449_);
v___x_5451_ = lean_unsigned_to_nat(2u);
v___x_5452_ = l_Lean_Syntax_getArg(v_stx_5412_, v___x_5451_);
v___x_5453_ = l_Lean_Syntax_isNone(v___x_5452_);
if (v___x_5453_ == 0)
{
uint8_t v___x_5454_; 
lean_dec(v_stx_5412_);
lean_inc(v___x_5452_);
v___x_5454_ = l_Lean_Syntax_matchesNull(v___x_5452_, v___x_5451_);
if (v___x_5454_ == 0)
{
lean_dec(v___x_5452_);
lean_dec(v___x_5450_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v_pat_x3f_5457_; lean_object* v_tgts_5458_; lean_object* v___y_5459_; uint8_t v___y_5460_; 
v_pat_x3f_5457_ = l_Lean_Syntax_getArg(v___x_5452_, v___x_5449_);
lean_dec(v___x_5452_);
v_tgts_5458_ = l_Lean_Syntax_getArgs(v___x_5450_);
lean_dec(v___x_5450_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v_pat_x3f_5457_, v_a_5417_, v_a_5418_, v_a_5419_, v_a_5420_);
v___y_5459_ = _res.v0;
v___y_5460_ = _res.v1;
}
if (v___y_5460_ == 0)
{
v___y_5423_ = v_tgts_5458_;
v_pat_5424_ = v___y_5459_;
v___y_5425_ = v_a_5413_;
v___y_5426_ = v_a_5414_;
v___y_5427_ = v_a_5415_;
v___y_5428_ = v_a_5416_;
v___y_5429_ = v_a_5417_;
v___y_5430_ = v_a_5418_;
v___y_5431_ = v_a_5419_;
v___y_5432_ = v_a_5420_;
goto v___jp_5422_;
}
else
{
uint8_t v_tag_5461_; 
lean_dec_ref(v_tgts_5458_);
v_tag_5461_ = 1;
struct lean_results_1 _res = {v___y_5459_, v_tag_5461_};
return _res;
}
}
}
else
{
lean_object* v___x_5462_; lean_object* v_tk_5463_; lean_object* v_tgts_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; 
lean_dec(v___x_5452_);
v___x_5462_ = lean_unsigned_to_nat(0u);
v_tk_5463_ = l_Lean_Syntax_getArg(v_stx_5412_, v___x_5462_);
lean_dec(v_stx_5412_);
v_tgts_5464_ = l_Lean_Syntax_getArgs(v___x_5450_);
lean_dec(v___x_5450_);
v___x_5465_ = lean_box(0);
v___x_5466_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5466_, 0, v_tk_5463_);
lean_ctor_set(v___x_5466_, 1, v___x_5465_);
v___y_5423_ = v_tgts_5464_;
v_pat_5424_ = v___x_5466_;
v___y_5425_ = v_a_5413_;
v___y_5426_ = v_a_5414_;
v___y_5427_ = v_a_5415_;
v___y_5428_ = v_a_5416_;
v___y_5429_ = v_a_5417_;
v___y_5430_ = v_a_5418_;
v___y_5431_ = v_a_5419_;
v___y_5432_ = v_a_5420_;
goto v___jp_5422_;
}
}
v___jp_5422_:
{
lean_object* v___x_5433_; size_t v_sz_5434_; size_t v___x_5435_; lean_object* v___y_5436_; uint8_t v___y_5437_; 
v___x_5433_ = l_Lean_Syntax_TSepArray_getElems___redArg(v___y_5423_);
lean_dec_ref(v___y_5423_);
v_sz_5434_ = lean_array_size(v___x_5433_);
v___x_5435_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg(v_sz_5434_, v___x_5435_, v___x_5433_, v___y_5429_, v___y_5431_, v___y_5432_);
v___y_5436_ = _res.v0;
v___y_5437_ = _res.v1;
}
if (v___y_5437_ == 0)
{
lean_object* v___y_5438_; uint8_t v___y_5439_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_5426_, v___y_5429_, v___y_5430_, v___y_5431_, v___y_5432_);
v___y_5438_ = _res.v0;
v___y_5439_ = _res.v1;
}
if (v___y_5439_ == 0)
{
lean_object* v___f_5440_; 
lean_inc(v___y_5438_);
v___f_5440_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___lam__0___boxed), 12, 3);
lean_closure_set(v___f_5440_, 0, v___y_5436_);
lean_closure_set(v___f_5440_, 1, v_pat_5424_);
lean_closure_set(v___f_5440_, 2, v___y_5438_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v___y_5438_, v___f_5440_, v___y_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_, v___y_5430_, v___y_5431_, v___y_5432_);
}
else
{
uint8_t v_tag_5443_; 
lean_dec(v___y_5436_);
lean_dec_ref(v_pat_5424_);
v_tag_5443_ = 1;
struct lean_results_1 _res = {v___y_5438_, v_tag_5443_};
return _res;
}
}
else
{
uint8_t v_tag_5444_; 
lean_dec_ref(v_pat_5424_);
v_tag_5444_ = 1;
struct lean_results_1 _res = {v___y_5436_, v_tag_5444_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___boxed(lean_object* v_stx_5467_, lean_object* v_a_5468_, lean_object* v_a_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_, lean_object* v_a_5473_, lean_object* v_a_5474_, lean_object* v_a_5475_, lean_object* v_a_5476_){
_start:
{
lean_object* v_res_5477_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases(v_stx_5467_, v_a_5468_, v_a_5469_, v_a_5470_, v_a_5471_, v_a_5472_, v_a_5473_, v_a_5474_, v_a_5475_);
v_res_5477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5477_, 0, _res.v0);
}
lean_dec(v_a_5475_);
lean_dec_ref(v_a_5474_);
lean_dec(v_a_5473_);
lean_dec_ref(v_a_5472_);
lean_dec(v_a_5471_);
lean_dec_ref(v_a_5470_);
lean_dec(v_a_5469_);
lean_dec_ref(v_a_5468_);
return v_res_5477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1(size_t v_sz_5478_, size_t v_i_5479_, lean_object* v_bs_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_, lean_object* v___y_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_, lean_object* v___y_5488_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___redArg(v_sz_5478_, v_i_5479_, v_bs_5480_, v___y_5485_, v___y_5487_, v___y_5488_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1___boxed(lean_object* v_sz_5492_, lean_object* v_i_5493_, lean_object* v_bs_5494_, lean_object* v___y_5495_, lean_object* v___y_5496_, lean_object* v___y_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_, lean_object* v___y_5503_){
_start:
{
size_t v_sz_boxed_5504_; size_t v_i_boxed_5505_; lean_object* v_res_5506_; 
v_sz_boxed_5504_ = lean_unbox_usize(v_sz_5492_);
lean_dec(v_sz_5492_);
v_i_boxed_5505_ = lean_unbox_usize(v_i_5493_);
lean_dec(v_i_5493_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__1(v_sz_boxed_5504_, v_i_boxed_5505_, v_bs_5494_, v___y_5495_, v___y_5496_, v___y_5497_, v___y_5498_, v___y_5499_, v___y_5500_, v___y_5501_, v___y_5502_);
v_res_5506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5506_, 0, _res.v0);
}
lean_dec(v___y_5502_);
lean_dec_ref(v___y_5501_);
lean_dec(v___y_5500_);
lean_dec_ref(v___y_5499_);
lean_dec(v___y_5498_);
lean_dec_ref(v___y_5497_);
lean_dec(v___y_5496_);
lean_dec_ref(v___y_5495_);
return v_res_5506_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1(){
_start:
{
lean_object* v___x_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
v___x_5543_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_5544_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___closed__1));
v___x_5545_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___closed__12));
v___x_5546_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5543_, v___x_5544_, v___x_5545_, v___x_5546_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___boxed(lean_object* v_a_5549_){
_start:
{
lean_object* v_res_5550_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1();
v_res_5550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5550_, 0, _res.v0);
}
return v_res_5550_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0(lean_object* v___x_5551_, lean_object* v___x_5552_, lean_object* v_a_5553_, lean_object* v___y_5554_, lean_object* v___y_5555_, lean_object* v___y_5556_, lean_object* v___y_5557_, lean_object* v___y_5558_, lean_object* v___y_5559_, lean_object* v___y_5560_, lean_object* v___y_5561_){
_start:
{
lean_object* v___y_5563_; uint8_t v___y_5564_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rcases(v___x_5551_, v___x_5552_, v_a_5553_, v___y_5556_, v___y_5557_, v___y_5558_, v___y_5559_, v___y_5560_, v___y_5561_);
v___y_5563_ = _res.v0;
v___y_5564_ = _res.v1;
}
if (v___y_5564_ == 0)
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___y_5563_, v___y_5555_, v___y_5558_, v___y_5559_, v___y_5560_, v___y_5561_);
}
else
{
uint8_t v_tag_5567_; 
v_tag_5567_ = 1;
struct lean_results_1 _res = {v___y_5563_, v_tag_5567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0___boxed(lean_object* v___x_5568_, lean_object* v___x_5569_, lean_object* v_a_5570_, lean_object* v___y_5571_, lean_object* v___y_5572_, lean_object* v___y_5573_, lean_object* v___y_5574_, lean_object* v___y_5575_, lean_object* v___y_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_, lean_object* v___y_5579_){
_start:
{
lean_object* v_res_5580_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0(v___x_5568_, v___x_5569_, v_a_5570_, v___y_5571_, v___y_5572_, v___y_5573_, v___y_5574_, v___y_5575_, v___y_5576_, v___y_5577_, v___y_5578_);
v_res_5580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5580_, 0, _res.v0);
}
lean_dec(v___y_5578_);
lean_dec_ref(v___y_5577_);
lean_dec(v___y_5576_);
lean_dec_ref(v___y_5575_);
lean_dec(v___y_5574_);
lean_dec_ref(v___y_5573_);
lean_dec(v___y_5572_);
lean_dec_ref(v___y_5571_);
return v_res_5580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1(lean_object* v___y_5581_, lean_object* v_val_5582_, lean_object* v_a_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_, lean_object* v___y_5590_, lean_object* v___y_5591_){
_start:
{
lean_object* v___y_5593_; uint8_t v___y_5594_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_obtainNone(v___y_5581_, v_val_5582_, v_a_5583_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_, v___y_5591_);
v___y_5593_ = _res.v0;
v___y_5594_ = _res.v1;
}
if (v___y_5594_ == 0)
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___y_5593_, v___y_5585_, v___y_5588_, v___y_5589_, v___y_5590_, v___y_5591_);
}
else
{
uint8_t v_tag_5597_; 
v_tag_5597_ = 1;
struct lean_results_1 _res = {v___y_5593_, v_tag_5597_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1___boxed(lean_object* v___y_5598_, lean_object* v_val_5599_, lean_object* v_a_5600_, lean_object* v___y_5601_, lean_object* v___y_5602_, lean_object* v___y_5603_, lean_object* v___y_5604_, lean_object* v___y_5605_, lean_object* v___y_5606_, lean_object* v___y_5607_, lean_object* v___y_5608_, lean_object* v___y_5609_){
_start:
{
lean_object* v_res_5610_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1(v___y_5598_, v_val_5599_, v_a_5600_, v___y_5601_, v___y_5602_, v___y_5603_, v___y_5604_, v___y_5605_, v___y_5606_, v___y_5607_, v___y_5608_);
v_res_5610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5610_, 0, _res.v0);
}
lean_dec(v___y_5608_);
lean_dec_ref(v___y_5607_);
lean_dec(v___y_5606_);
lean_dec_ref(v___y_5605_);
lean_dec(v___y_5604_);
lean_dec_ref(v___y_5603_);
lean_dec(v___y_5602_);
lean_dec_ref(v___y_5601_);
return v_res_5610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg(lean_object* v_msg_5611_, lean_object* v___y_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_, lean_object* v___y_5615_){
_start:
{
lean_object* v_ref_5617_; lean_object* v___y_5618_; uint8_t v___y_5619_; lean_object* v___x_5620_; uint8_t v_tag_5621_; 
v_ref_5617_ = lean_ctor_get(v___y_5614_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_processConstructors_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__8_spec__9(v_msg_5611_, v___y_5612_, v___y_5613_, v___y_5614_, v___y_5615_);
v___y_5618_ = _res.v0;
v___y_5619_ = _res.v1;
}
lean_inc(v_ref_5617_);
v___x_5620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5620_, 0, v_ref_5617_);
lean_ctor_set(v___x_5620_, 1, v___y_5618_);
v_tag_5621_ = 1;
struct lean_results_1 _res = {v___x_5620_, v_tag_5621_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg___boxed(lean_object* v_msg_5622_, lean_object* v___y_5623_, lean_object* v___y_5624_, lean_object* v___y_5625_, lean_object* v___y_5626_, lean_object* v___y_5627_){
_start:
{
lean_object* v_res_5628_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg(v_msg_5622_, v___y_5623_, v___y_5624_, v___y_5625_, v___y_5626_);
v_res_5628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5628_, 0, _res.v0);
}
lean_dec(v___y_5626_);
lean_dec_ref(v___y_5625_);
lean_dec(v___y_5624_);
lean_dec_ref(v___y_5623_);
return v_res_5628_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0(size_t v_sz_5629_, size_t v_i_5630_, lean_object* v_bs_5631_){
_start:
{
uint8_t v___x_5632_; 
v___x_5632_ = lean_usize_dec_lt(v_i_5630_, v_sz_5629_);
if (v___x_5632_ == 0)
{
return v_bs_5631_;
}
else
{
lean_object* v_v_5633_; lean_object* v___x_5634_; lean_object* v_bs_x27_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; size_t v___x_5638_; size_t v___x_5639_; lean_object* v___x_5640_; 
v_v_5633_ = lean_array_uget(v_bs_5631_, v_i_5630_);
v___x_5634_ = lean_unsigned_to_nat(0u);
v_bs_x27_5635_ = lean_array_uset(v_bs_5631_, v_i_5630_, v___x_5634_);
v___x_5636_ = lean_box(0);
v___x_5637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5637_, 0, v___x_5636_);
lean_ctor_set(v___x_5637_, 1, v_v_5633_);
v___x_5638_ = ((size_t)1ULL);
v___x_5639_ = lean_usize_add(v_i_5630_, v___x_5638_);
v___x_5640_ = lean_array_uset(v_bs_x27_5635_, v_i_5630_, v___x_5637_);
v_i_5630_ = v___x_5639_;
v_bs_5631_ = v___x_5640_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0___boxed(lean_object* v_sz_5642_, lean_object* v_i_5643_, lean_object* v_bs_5644_){
_start:
{
size_t v_sz_boxed_5645_; size_t v_i_boxed_5646_; lean_object* v_res_5647_; 
v_sz_boxed_5645_ = lean_unbox_usize(v_sz_5642_);
lean_dec(v_sz_5642_);
v_i_boxed_5646_ = lean_unbox_usize(v_i_5643_);
lean_dec(v_i_5643_);
v_res_5647_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0(v_sz_boxed_5645_, v_i_boxed_5646_, v_bs_5644_);
return v_res_5647_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5(void){
_start:
{
lean_object* v___x_5658_; lean_object* v___x_5659_; 
v___x_5658_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__4));
v___x_5659_ = l_Lean_stringToMessageData(v___x_5658_);
return v___x_5659_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain(lean_object* v_stx_5660_, lean_object* v_a_5661_, lean_object* v_a_5662_, lean_object* v_a_5663_, lean_object* v_a_5664_, lean_object* v_a_5665_, lean_object* v_a_5666_, lean_object* v_a_5667_, lean_object* v_a_5668_){
_start:
{
lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5675_; lean_object* v___y_5676_; lean_object* v___y_5677_; lean_object* v___y_5678_; lean_object* v___y_5679_; lean_object* v___y_5680_; lean_object* v___x_5687_; uint8_t v___x_5688_; 
v___x_5687_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1));
lean_inc(v_stx_5660_);
v___x_5688_ = l_Lean_Syntax_isOfKind(v_stx_5660_, v___x_5687_);
if (v___x_5688_ == 0)
{
lean_dec(v_stx_5660_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v___x_5691_; lean_object* v_tk_5692_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; lean_object* v___y_5697_; lean_object* v___y_5698_; lean_object* v___y_5699_; lean_object* v___y_5700_; lean_object* v___y_5701_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; lean_object* v___y_5717_; lean_object* v___y_5718_; lean_object* v___y_5719_; lean_object* v___y_5720_; lean_object* v___y_5721_; lean_object* v___y_5722_; lean_object* v___y_5723_; lean_object* v___y_5724_; lean_object* v___y_5725_; lean_object* v___y_5726_; lean_object* v_a_5727_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v_val_x3f_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5748_; lean_object* v___y_5749_; lean_object* v___y_5750_; lean_object* v___y_5751_; lean_object* v___y_5752_; lean_object* v___x_5765_; lean_object* v___y_5767_; lean_object* v___y_5768_; lean_object* v_ty_x3f_5769_; lean_object* v___y_5770_; lean_object* v___y_5771_; lean_object* v___y_5772_; lean_object* v___y_5773_; lean_object* v___y_5774_; lean_object* v___y_5775_; lean_object* v___y_5776_; lean_object* v___y_5777_; lean_object* v_pat_x3f_5789_; lean_object* v___y_5790_; lean_object* v___y_5791_; lean_object* v___y_5792_; lean_object* v___y_5793_; lean_object* v___y_5794_; lean_object* v___y_5795_; lean_object* v___y_5796_; lean_object* v___y_5797_; lean_object* v___x_5807_; uint8_t v___x_5808_; 
v___x_5691_ = lean_unsigned_to_nat(0u);
v_tk_5692_ = l_Lean_Syntax_getArg(v_stx_5660_, v___x_5691_);
v___x_5765_ = lean_unsigned_to_nat(1u);
v___x_5807_ = l_Lean_Syntax_getArg(v_stx_5660_, v___x_5765_);
v___x_5808_ = l_Lean_Syntax_isNone(v___x_5807_);
if (v___x_5808_ == 0)
{
uint8_t v___x_5809_; 
lean_inc(v___x_5807_);
v___x_5809_ = l_Lean_Syntax_matchesNull(v___x_5807_, v___x_5765_);
if (v___x_5809_ == 0)
{
lean_dec(v___x_5807_);
lean_dec(v_tk_5692_);
lean_dec(v_stx_5660_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v_pat_x3f_5812_; lean_object* v___x_5813_; uint8_t v___x_5814_; 
v_pat_x3f_5812_ = l_Lean_Syntax_getArg(v___x_5807_, v___x_5691_);
lean_dec(v___x_5807_);
v___x_5813_ = ((lean_object*)(l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0___closed__1));
lean_inc(v_pat_x3f_5812_);
v___x_5814_ = l_Lean_Syntax_isOfKind(v_pat_x3f_5812_, v___x_5813_);
if (v___x_5814_ == 0)
{
lean_dec(v_pat_x3f_5812_);
lean_dec(v_tk_5692_);
lean_dec(v_stx_5660_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v___x_5817_; 
v___x_5817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5817_, 0, v_pat_x3f_5812_);
v_pat_x3f_5789_ = v___x_5817_;
v___y_5790_ = v_a_5661_;
v___y_5791_ = v_a_5662_;
v___y_5792_ = v_a_5663_;
v___y_5793_ = v_a_5664_;
v___y_5794_ = v_a_5665_;
v___y_5795_ = v_a_5666_;
v___y_5796_ = v_a_5667_;
v___y_5797_ = v_a_5668_;
goto v___jp_5788_;
}
}
}
else
{
lean_object* v___x_5818_; 
lean_dec(v___x_5807_);
v___x_5818_ = lean_box(0);
v_pat_x3f_5789_ = v___x_5818_;
v___y_5790_ = v_a_5661_;
v___y_5791_ = v_a_5662_;
v___y_5792_ = v_a_5663_;
v___y_5793_ = v_a_5664_;
v___y_5794_ = v_a_5665_;
v___y_5795_ = v_a_5666_;
v___y_5796_ = v_a_5667_;
v___y_5797_ = v_a_5668_;
goto v___jp_5788_;
}
v___jp_5693_:
{
lean_object* v___x_5705_; lean_object* v___x_5706_; size_t v_sz_5707_; size_t v___x_5708_; lean_object* v___x_5709_; lean_object* v___y_5710_; uint8_t v___y_5711_; 
v___x_5705_ = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_typed_x3f(v_tk_5692_, v___y_5704_, v___y_5698_);
lean_dec(v___y_5698_);
v___x_5706_ = l_Lean_Syntax_TSepArray_getElems___redArg(v___y_5702_);
lean_dec_ref(v___y_5702_);
v_sz_5707_ = lean_array_size(v___x_5706_);
v___x_5708_ = ((size_t)0ULL);
v___x_5709_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__0(v_sz_5707_, v___x_5708_, v___x_5706_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_5699_, v___y_5696_, v___y_5703_, v___y_5701_, v___y_5697_);
v___y_5710_ = _res.v0;
v___y_5711_ = _res.v1;
}
if (v___y_5711_ == 0)
{
lean_object* v___f_5712_; 
lean_inc(v___y_5710_);
v___f_5712_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__0___boxed), 12, 3);
lean_closure_set(v___f_5712_, 0, v___x_5709_);
lean_closure_set(v___f_5712_, 1, v___x_5705_);
lean_closure_set(v___f_5712_, 2, v___y_5710_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v___y_5710_, v___f_5712_, v___y_5700_, v___y_5699_, v___y_5695_, v___y_5694_, v___y_5696_, v___y_5703_, v___y_5701_, v___y_5697_);
}
else
{
uint8_t v_tag_5715_; 
lean_dec_ref(v___x_5709_);
lean_dec_ref(v___x_5705_);
v_tag_5715_ = 1;
struct lean_results_1 _res = {v___y_5710_, v_tag_5715_};
return _res;
}
}
v___jp_5716_:
{
if (lean_obj_tag(v___y_5723_) == 1)
{
if (!lean_is_scalar(v_a_5727_))
{
lean_object* v_val_5731_; lean_object* v_val_5732_; 
v_val_5731_ = lean_ctor_get(v___y_5723_, 0);
lean_inc(v_val_5731_);
lean_dec_ref_known(v___y_5723_, 1);
v_val_5732_ = lean_ctor_get(v_a_5727_, 0);
lean_inc(v_val_5732_);
lean_dec_ref_known(v_a_5727_, 1);
v___y_5694_ = v___y_5717_;
v___y_5695_ = v___y_5718_;
v___y_5696_ = v___y_5719_;
v___y_5697_ = v___y_5721_;
v___y_5698_ = v___y_5720_;
v___y_5699_ = v___y_5722_;
v___y_5700_ = v___y_5724_;
v___y_5701_ = v___y_5725_;
v___y_5702_ = v_val_5731_;
v___y_5703_ = v___y_5726_;
v___y_5704_ = v_val_5732_;
goto v___jp_5693_;
}
else
{
lean_object* v_val_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; 
v_val_5728_ = lean_ctor_get(v___y_5723_, 0);
lean_inc(v_val_5728_);
lean_dec_ref_known(v___y_5723_, 1);
v___x_5729_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_instInhabited___closed__1));
lean_inc(v_tk_5692_);
v___x_5730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5730_, 0, v_tk_5692_);
lean_ctor_set(v___x_5730_, 1, v___x_5729_);
v___y_5694_ = v___y_5717_;
v___y_5695_ = v___y_5718_;
v___y_5696_ = v___y_5719_;
v___y_5697_ = v___y_5721_;
v___y_5698_ = v___y_5720_;
v___y_5699_ = v___y_5722_;
v___y_5700_ = v___y_5724_;
v___y_5701_ = v___y_5725_;
v___y_5702_ = v_val_5728_;
v___y_5703_ = v___y_5726_;
v___y_5704_ = v___x_5730_;
goto v___jp_5693_;
}
}
else
{
lean_dec(v___y_5723_);
if (lean_obj_tag(v___y_5720_) == 1)
{
if (!lean_is_scalar(v_a_5727_))
{
lean_object* v_val_5736_; lean_object* v_val_5737_; 
lean_dec(v_tk_5692_);
v_val_5736_ = lean_ctor_get(v___y_5720_, 0);
lean_inc(v_val_5736_);
lean_dec_ref_known(v___y_5720_, 1);
v_val_5737_ = lean_ctor_get(v_a_5727_, 0);
lean_inc(v_val_5737_);
lean_dec_ref_known(v_a_5727_, 1);
v___y_5671_ = v_val_5736_;
v___y_5672_ = v___y_5717_;
v___y_5673_ = v___y_5718_;
v___y_5674_ = v___y_5719_;
v___y_5675_ = v___y_5721_;
v___y_5676_ = v___y_5722_;
v___y_5677_ = v___y_5724_;
v___y_5678_ = v___y_5725_;
v___y_5679_ = v___y_5726_;
v___y_5680_ = v_val_5737_;
goto v___jp_5670_;
}
else
{
lean_object* v_val_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; 
v_val_5733_ = lean_ctor_get(v___y_5720_, 0);
lean_inc(v_val_5733_);
lean_dec_ref_known(v___y_5720_, 1);
v___x_5734_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__3));
v___x_5735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5735_, 0, v_tk_5692_);
lean_ctor_set(v___x_5735_, 1, v___x_5734_);
v___y_5671_ = v_val_5733_;
v___y_5672_ = v___y_5717_;
v___y_5673_ = v___y_5718_;
v___y_5674_ = v___y_5719_;
v___y_5675_ = v___y_5721_;
v___y_5676_ = v___y_5722_;
v___y_5677_ = v___y_5724_;
v___y_5678_ = v___y_5725_;
v___y_5679_ = v___y_5726_;
v___y_5680_ = v___x_5735_;
goto v___jp_5670_;
}
}
else
{
lean_object* v___x_5738_; 
lean_dec(v_a_5727_);
lean_dec(v___y_5720_);
lean_dec(v_tk_5692_);
v___x_5738_ = lean_obj_once(&l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5, &l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5_once, _init_l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__5);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg(v___x_5738_, v___y_5719_, v___y_5726_, v___y_5725_, v___y_5721_);
}
}
}
v___jp_5741_:
{
if (!lean_is_scalar(v___y_5742_))
{
lean_object* v_val_5754_; lean_object* v___x_5756_; uint8_t v_isShared_5757_; uint8_t v_isSharedCheck_5764_; 
v_val_5754_ = lean_ctor_get(v___y_5742_, 0);
v_isSharedCheck_5764_ = !lean_is_exclusive(v___y_5742_);
if (v_isSharedCheck_5764_ == 0)
{
v___x_5756_ = v___y_5742_;
v_isShared_5757_ = v_isSharedCheck_5764_;
goto v_resetjp_5755_;
}
else
{
lean_inc(v_val_5754_);
lean_dec(v___y_5742_);
v___x_5756_ = lean_box(0);
v_isShared_5757_ = v_isSharedCheck_5764_;
goto v_resetjp_5755_;
}
v_resetjp_5755_:
{
lean_object* v___y_5758_; uint8_t v___y_5759_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_RCasesPatt_parse(v_val_5754_, v___y_5749_, v___y_5750_, v___y_5751_, v___y_5752_);
v___y_5758_ = _res.v0;
v___y_5759_ = _res.v1;
}
if (v___y_5759_ == 0)
{
lean_object* v___x_5761_; 
if (v_isShared_5757_ == 0)
{
lean_ctor_set(v___x_5756_, 0, v___y_5758_);
v___x_5761_ = v___x_5756_;
goto v_reusejp_5760_;
}
else
{
lean_object* v_reuseFailAlloc_5762_; 
v_reuseFailAlloc_5762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5762_, 0, v___y_5758_);
v___x_5761_ = v_reuseFailAlloc_5762_;
goto v_reusejp_5760_;
}
v_reusejp_5760_:
{
v___y_5717_ = v___y_5748_;
v___y_5718_ = v___y_5747_;
v___y_5719_ = v___y_5749_;
v___y_5720_ = v___y_5743_;
v___y_5721_ = v___y_5752_;
v___y_5722_ = v___y_5746_;
v___y_5723_ = v_val_x3f_5744_;
v___y_5724_ = v___y_5745_;
v___y_5725_ = v___y_5751_;
v___y_5726_ = v___y_5750_;
v_a_5727_ = v___x_5761_;
goto v___jp_5716_;
}
}
else
{
uint8_t v_tag_5763_; 
lean_del_object(v___x_5756_);
lean_dec(v_val_x3f_5744_);
lean_dec(v___y_5743_);
lean_dec(v_tk_5692_);
v_tag_5763_ = 1;
struct lean_results_1 _res = {v___y_5758_, v_tag_5763_};
return _res;
}
}
}
else
{
lean_object* v___x_5753_; 
v___x_5753_ = lean_box(0);
v___y_5717_ = v___y_5748_;
v___y_5718_ = v___y_5747_;
v___y_5719_ = v___y_5749_;
v___y_5720_ = v___y_5743_;
v___y_5721_ = v___y_5752_;
v___y_5722_ = v___y_5746_;
v___y_5723_ = v_val_x3f_5744_;
v___y_5724_ = v___y_5745_;
v___y_5725_ = v___y_5751_;
v___y_5726_ = v___y_5750_;
v_a_5727_ = v___x_5753_;
goto v___jp_5716_;
}
}
v___jp_5766_:
{
lean_object* v___x_5778_; lean_object* v___x_5779_; uint8_t v___x_5780_; 
v___x_5778_ = lean_unsigned_to_nat(3u);
v___x_5779_ = l_Lean_Syntax_getArg(v_stx_5660_, v___x_5778_);
lean_dec(v_stx_5660_);
v___x_5780_ = l_Lean_Syntax_isNone(v___x_5779_);
if (v___x_5780_ == 0)
{
uint8_t v___x_5781_; 
lean_inc(v___x_5779_);
v___x_5781_ = l_Lean_Syntax_matchesNull(v___x_5779_, v___y_5768_);
if (v___x_5781_ == 0)
{
lean_dec(v___x_5779_);
lean_dec(v_ty_x3f_5769_);
lean_dec(v___y_5767_);
lean_dec(v_tk_5692_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v___x_5784_; lean_object* v_val_x3f_5785_; lean_object* v___x_5786_; 
v___x_5784_ = l_Lean_Syntax_getArg(v___x_5779_, v___x_5765_);
lean_dec(v___x_5779_);
v_val_x3f_5785_ = l_Lean_Syntax_getArgs(v___x_5784_);
lean_dec(v___x_5784_);
v___x_5786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5786_, 0, v_val_x3f_5785_);
v___y_5742_ = v___y_5767_;
v___y_5743_ = v_ty_x3f_5769_;
v_val_x3f_5744_ = v___x_5786_;
v___y_5745_ = v___y_5770_;
v___y_5746_ = v___y_5771_;
v___y_5747_ = v___y_5772_;
v___y_5748_ = v___y_5773_;
v___y_5749_ = v___y_5774_;
v___y_5750_ = v___y_5775_;
v___y_5751_ = v___y_5776_;
v___y_5752_ = v___y_5777_;
goto v___jp_5741_;
}
}
else
{
lean_object* v___x_5787_; 
lean_dec(v___x_5779_);
v___x_5787_ = lean_box(0);
v___y_5742_ = v___y_5767_;
v___y_5743_ = v_ty_x3f_5769_;
v_val_x3f_5744_ = v___x_5787_;
v___y_5745_ = v___y_5770_;
v___y_5746_ = v___y_5771_;
v___y_5747_ = v___y_5772_;
v___y_5748_ = v___y_5773_;
v___y_5749_ = v___y_5774_;
v___y_5750_ = v___y_5775_;
v___y_5751_ = v___y_5776_;
v___y_5752_ = v___y_5777_;
goto v___jp_5741_;
}
}
v___jp_5788_:
{
lean_object* v___x_5798_; lean_object* v___x_5799_; uint8_t v___x_5800_; 
v___x_5798_ = lean_unsigned_to_nat(2u);
v___x_5799_ = l_Lean_Syntax_getArg(v_stx_5660_, v___x_5798_);
v___x_5800_ = l_Lean_Syntax_isNone(v___x_5799_);
if (v___x_5800_ == 0)
{
uint8_t v___x_5801_; 
lean_inc(v___x_5799_);
v___x_5801_ = l_Lean_Syntax_matchesNull(v___x_5799_, v___x_5798_);
if (v___x_5801_ == 0)
{
lean_dec(v___x_5799_);
lean_dec(v_pat_x3f_5789_);
lean_dec(v_tk_5692_);
lean_dec(v_stx_5660_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v_ty_x3f_5804_; lean_object* v___x_5805_; 
v_ty_x3f_5804_ = l_Lean_Syntax_getArg(v___x_5799_, v___x_5765_);
lean_dec(v___x_5799_);
v___x_5805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5805_, 0, v_ty_x3f_5804_);
v___y_5767_ = v_pat_x3f_5789_;
v___y_5768_ = v___x_5798_;
v_ty_x3f_5769_ = v___x_5805_;
v___y_5770_ = v___y_5790_;
v___y_5771_ = v___y_5791_;
v___y_5772_ = v___y_5792_;
v___y_5773_ = v___y_5793_;
v___y_5774_ = v___y_5794_;
v___y_5775_ = v___y_5795_;
v___y_5776_ = v___y_5796_;
v___y_5777_ = v___y_5797_;
goto v___jp_5766_;
}
}
else
{
lean_object* v___x_5806_; 
lean_dec(v___x_5799_);
v___x_5806_ = lean_box(0);
v___y_5767_ = v_pat_x3f_5789_;
v___y_5768_ = v___x_5798_;
v_ty_x3f_5769_ = v___x_5806_;
v___y_5770_ = v___y_5790_;
v___y_5771_ = v___y_5791_;
v___y_5772_ = v___y_5792_;
v___y_5773_ = v___y_5793_;
v___y_5774_ = v___y_5794_;
v___y_5775_ = v___y_5795_;
v___y_5776_ = v___y_5796_;
v___y_5777_ = v___y_5797_;
goto v___jp_5766_;
}
}
}
v___jp_5670_:
{
lean_object* v___y_5681_; uint8_t v___y_5682_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_5676_, v___y_5674_, v___y_5679_, v___y_5678_, v___y_5675_);
v___y_5681_ = _res.v0;
v___y_5682_ = _res.v1;
}
if (v___y_5682_ == 0)
{
lean_object* v___f_5683_; 
lean_inc(v___y_5681_);
v___f_5683_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___lam__1___boxed), 12, 3);
lean_closure_set(v___f_5683_, 0, v___y_5680_);
lean_closure_set(v___f_5683_, 1, v___y_5671_);
lean_closure_set(v___f_5683_, 2, v___y_5681_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v___y_5681_, v___f_5683_, v___y_5677_, v___y_5676_, v___y_5673_, v___y_5672_, v___y_5674_, v___y_5679_, v___y_5678_, v___y_5675_);
}
else
{
uint8_t v_tag_5686_; 
lean_dec_ref(v___y_5680_);
lean_dec(v___y_5671_);
v_tag_5686_ = 1;
struct lean_results_1 _res = {v___y_5681_, v_tag_5686_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___boxed(lean_object* v_stx_5819_, lean_object* v_a_5820_, lean_object* v_a_5821_, lean_object* v_a_5822_, lean_object* v_a_5823_, lean_object* v_a_5824_, lean_object* v_a_5825_, lean_object* v_a_5826_, lean_object* v_a_5827_, lean_object* v_a_5828_){
_start:
{
lean_object* v_res_5829_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain(v_stx_5819_, v_a_5820_, v_a_5821_, v_a_5822_, v_a_5823_, v_a_5824_, v_a_5825_, v_a_5826_, v_a_5827_);
v_res_5829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5829_, 0, _res.v0);
}
lean_dec(v_a_5827_);
lean_dec_ref(v_a_5826_);
lean_dec(v_a_5825_);
lean_dec_ref(v_a_5824_);
lean_dec(v_a_5823_);
lean_dec_ref(v_a_5822_);
lean_dec(v_a_5821_);
lean_dec_ref(v_a_5820_);
return v_res_5829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1(lean_object* v_00_u03b1_5830_, lean_object* v_msg_5831_, lean_object* v___y_5832_, lean_object* v___y_5833_, lean_object* v___y_5834_, lean_object* v___y_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___redArg(v_msg_5831_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1___boxed(lean_object* v_00_u03b1_5843_, lean_object* v_msg_5844_, lean_object* v___y_5845_, lean_object* v___y_5846_, lean_object* v___y_5847_, lean_object* v___y_5848_, lean_object* v___y_5849_, lean_object* v___y_5850_, lean_object* v___y_5851_, lean_object* v___y_5852_, lean_object* v___y_5853_){
_start:
{
lean_object* v_res_5854_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain_spec__1(v_00_u03b1_5843_, v_msg_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
v_res_5854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5854_, 0, _res.v0);
}
lean_dec(v___y_5852_);
lean_dec_ref(v___y_5851_);
lean_dec(v___y_5850_);
lean_dec_ref(v___y_5849_);
lean_dec(v___y_5848_);
lean_dec_ref(v___y_5847_);
lean_dec(v___y_5846_);
lean_dec_ref(v___y_5845_);
return v_res_5854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1(){
_start:
{
lean_object* v___x_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; 
v___x_5860_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_5861_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___closed__1));
v___x_5862_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___closed__1));
v___x_5863_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5860_, v___x_5861_, v___x_5862_, v___x_5863_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___boxed(lean_object* v_a_5866_){
_start:
{
lean_object* v_res_5867_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1();
v_res_5867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5867_, 0, _res.v0);
}
return v_res_5867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0(lean_object* v_pats_5868_, lean_object* v_ty_x3f_5869_, lean_object* v_a_5870_, lean_object* v___y_5871_, lean_object* v___y_5872_, lean_object* v___y_5873_, lean_object* v___y_5874_, lean_object* v___y_5875_, lean_object* v___y_5876_, lean_object* v___y_5877_, lean_object* v___y_5878_){
_start:
{
lean_object* v___y_5880_; uint8_t v___y_5881_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_RCases_rintro(v_pats_5868_, v_ty_x3f_5869_, v_a_5870_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_, v___y_5877_, v___y_5878_);
v___y_5880_ = _res.v0;
v___y_5881_ = _res.v1;
}
if (v___y_5881_ == 0)
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___y_5880_, v___y_5872_, v___y_5875_, v___y_5876_, v___y_5877_, v___y_5878_);
}
else
{
uint8_t v_tag_5884_; 
v_tag_5884_ = 1;
struct lean_results_1 _res = {v___y_5880_, v_tag_5884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0___boxed(lean_object* v_pats_5885_, lean_object* v_ty_x3f_5886_, lean_object* v_a_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_, lean_object* v___y_5890_, lean_object* v___y_5891_, lean_object* v___y_5892_, lean_object* v___y_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_, lean_object* v___y_5896_){
_start:
{
lean_object* v_res_5897_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0(v_pats_5885_, v_ty_x3f_5886_, v_a_5887_, v___y_5888_, v___y_5889_, v___y_5890_, v___y_5891_, v___y_5892_, v___y_5893_, v___y_5894_, v___y_5895_);
v_res_5897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5897_, 0, _res.v0);
}
lean_dec(v___y_5895_);
lean_dec_ref(v___y_5894_);
lean_dec(v___y_5893_);
lean_dec_ref(v___y_5892_);
lean_dec(v___y_5891_);
lean_dec_ref(v___y_5890_);
lean_dec(v___y_5889_);
lean_dec_ref(v___y_5888_);
return v_res_5897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro(lean_object* v_stx_5904_, lean_object* v_a_5905_, lean_object* v_a_5906_, lean_object* v_a_5907_, lean_object* v_a_5908_, lean_object* v_a_5909_, lean_object* v_a_5910_, lean_object* v_a_5911_, lean_object* v_a_5912_){
_start:
{
lean_object* v___x_5914_; uint8_t v___x_5915_; 
v___x_5914_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1));
lean_inc(v_stx_5904_);
v___x_5915_ = l_Lean_Syntax_isOfKind(v_stx_5904_, v___x_5914_);
if (v___x_5915_ == 0)
{
lean_dec(v_stx_5904_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v___x_5918_; lean_object* v___x_5919_; lean_object* v_ty_x3f_5921_; lean_object* v___y_5922_; lean_object* v___y_5923_; lean_object* v___y_5924_; lean_object* v___y_5925_; lean_object* v___y_5926_; lean_object* v___y_5927_; lean_object* v___y_5928_; lean_object* v___y_5929_; lean_object* v___x_5937_; lean_object* v___x_5938_; uint8_t v___x_5939_; 
v___x_5918_ = lean_unsigned_to_nat(1u);
v___x_5919_ = l_Lean_Syntax_getArg(v_stx_5904_, v___x_5918_);
v___x_5937_ = lean_unsigned_to_nat(2u);
v___x_5938_ = l_Lean_Syntax_getArg(v_stx_5904_, v___x_5937_);
lean_dec(v_stx_5904_);
v___x_5939_ = l_Lean_Syntax_isNone(v___x_5938_);
if (v___x_5939_ == 0)
{
uint8_t v___x_5940_; 
lean_inc(v___x_5938_);
v___x_5940_ = l_Lean_Syntax_matchesNull(v___x_5938_, v___x_5937_);
if (v___x_5940_ == 0)
{
lean_dec(v___x_5938_);
lean_dec(v___x_5919_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__0___redArg();
}
else
{
lean_object* v_ty_x3f_5943_; lean_object* v___x_5944_; 
v_ty_x3f_5943_ = l_Lean_Syntax_getArg(v___x_5938_, v___x_5918_);
lean_dec(v___x_5938_);
v___x_5944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5944_, 0, v_ty_x3f_5943_);
v_ty_x3f_5921_ = v___x_5944_;
v___y_5922_ = v_a_5905_;
v___y_5923_ = v_a_5906_;
v___y_5924_ = v_a_5907_;
v___y_5925_ = v_a_5908_;
v___y_5926_ = v_a_5909_;
v___y_5927_ = v_a_5910_;
v___y_5928_ = v_a_5911_;
v___y_5929_ = v_a_5912_;
goto v___jp_5920_;
}
}
else
{
lean_object* v___x_5945_; 
lean_dec(v___x_5938_);
v___x_5945_ = lean_box(0);
v_ty_x3f_5921_ = v___x_5945_;
v___y_5922_ = v_a_5905_;
v___y_5923_ = v_a_5906_;
v___y_5924_ = v_a_5907_;
v___y_5925_ = v_a_5908_;
v___y_5926_ = v_a_5909_;
v___y_5927_ = v_a_5910_;
v___y_5928_ = v_a_5911_;
v___y_5929_ = v_a_5912_;
goto v___jp_5920_;
}
v___jp_5920_:
{
lean_object* v_pats_5930_; lean_object* v___y_5931_; uint8_t v___y_5932_; 
v_pats_5930_ = l_Lean_Syntax_getArgs(v___x_5919_);
lean_dec(v___x_5919_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_5923_, v___y_5926_, v___y_5927_, v___y_5928_, v___y_5929_);
v___y_5931_ = _res.v0;
v___y_5932_ = _res.v1;
}
if (v___y_5932_ == 0)
{
lean_object* v___f_5933_; 
lean_inc(v___y_5931_);
v___f_5933_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___lam__0___boxed), 12, 3);
lean_closure_set(v___f_5933_, 0, v_pats_5930_);
lean_closure_set(v___f_5933_, 1, v_ty_x3f_5921_);
lean_closure_set(v___f_5933_, 2, v___y_5931_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases_spec__2___redArg(v___y_5931_, v___f_5933_, v___y_5922_, v___y_5923_, v___y_5924_, v___y_5925_, v___y_5926_, v___y_5927_, v___y_5928_, v___y_5929_);
}
else
{
uint8_t v_tag_5936_; 
lean_dec_ref(v_pats_5930_);
lean_dec(v_ty_x3f_5921_);
v_tag_5936_ = 1;
struct lean_results_1 _res = {v___y_5931_, v_tag_5936_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___boxed(lean_object* v_stx_5946_, lean_object* v_a_5947_, lean_object* v_a_5948_, lean_object* v_a_5949_, lean_object* v_a_5950_, lean_object* v_a_5951_, lean_object* v_a_5952_, lean_object* v_a_5953_, lean_object* v_a_5954_, lean_object* v_a_5955_){
_start:
{
lean_object* v_res_5956_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro(v_stx_5946_, v_a_5947_, v_a_5948_, v_a_5949_, v_a_5950_, v_a_5951_, v_a_5952_, v_a_5953_, v_a_5954_);
v_res_5956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5956_, 0, _res.v0);
}
lean_dec(v_a_5954_);
lean_dec_ref(v_a_5953_);
lean_dec(v_a_5952_);
lean_dec_ref(v_a_5951_);
lean_dec(v_a_5950_);
lean_dec_ref(v_a_5949_);
lean_dec(v_a_5948_);
lean_dec_ref(v_a_5947_);
return v_res_5956_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1(){
_start:
{
lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; 
v___x_5962_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_5963_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___closed__1));
v___x_5964_ = ((lean_object*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___closed__1));
v___x_5965_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5962_, v___x_5963_, v___x_5964_, v___x_5965_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___boxed(lean_object* v_a_5968_){
_start:
{
lean_object* v_res_5969_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1();
v_res_5969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5969_, 0, _res.v0);
}
return v_res_5969_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Induction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Binders(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Generalize(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_RCases(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Generalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_initFn_00___x40_Lean_Elab_Tactic_RCases_1136698826____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_Tactic_RCases_linter_unusedRCasesPattern = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_Tactic_RCases_linter_unusedRCasesPattern);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalObtain__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro___regBuiltin___private_Lean_Elab_Tactic_RCases_0__Lean_Elab_Tactic_RCases_evalRIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_RCases(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Induction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_Elab_Binders(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Generalize(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_RCases(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Generalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_RCases(builtin);
}
#ifdef __cplusplus
}
#endif
