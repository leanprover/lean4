// Lean compiler output
// Module: Lean.Elab.Tactic.Conv.Congr
// Imports: public import Lean.Meta.Tactic.Simp.Main public import Lean.Meta.Tactic.Congr public import Lean.Elab.Tactic.Conv.Basic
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
uint8_t l_Lean_Expr_isArrow(lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Conv_mkConvGoalFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Conv_markAsConvGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Conv_getLhsRhsCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getCongrSimpKindsForArgZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrSimpCore_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
struct lean_results_1 l_Lean_Meta_getCongrSimpKinds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedParamInfo_default;
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
lean_object* l_Lean_Meta_appendTag(lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isExplicit(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FunInfo_getArity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getNat(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalSkip___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalSkip___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalSkip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalSkip___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Conv"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "skip"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(5, 180, 41, 36, 18, 201, 24, 192)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "evalSkip"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(179, 156, 141, 182, 43, 233, 45, 238)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(95) << 1) | 1)),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(95) << 1) | 1)),((lean_object*)(((size_t)(88) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__0_value),((lean_object*)(((size_t)(47) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__1_value),((lean_object*)(((size_t)(88) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(95) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(95) << 1) | 1)),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__3_value),((lean_object*)(((size_t)(51) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__4_value),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "'apply implies_congr' unexpected result"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "implies_congr"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 71, 54, 187, 9, 73, 178, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Elab.Tactic.Conv.Congr"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Elab.Tactic.Conv.Congr.0.Lean.Elab.Tactic.Conv.mkCongrThm"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__0_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`congr` conv tactic failed to create congruence theorem"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "invalid `"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "` conv tactic, failed to resolve"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\n=\?="};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "` conv tactic failed, equality expected"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Conv_congr_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "invalid `congr` conv tactic, application or implication expected"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congr___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congr(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_Tactic_Conv_evalCongr_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Conv_evalCongr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalCongr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalCongr___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalCongr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalCongr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(16, 182, 72, 178, 102, 27, 55, 200)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "evalCongr"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 20, 53, 193, 93, 21, 59, 83)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(75) << 1) | 1)),((lean_object*)(((size_t)(48) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(76) << 1) | 1)),((lean_object*)(((size_t)(64) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__0_value),((lean_object*)(((size_t)(48) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__1_value),((lean_object*)(((size_t)(64) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(75) << 1) | 1)),((lean_object*)(((size_t)(52) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(75) << 1) | 1)),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__3_value),((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__4_value),((lean_object*)(((size_t)(61) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "arg 0"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__0_value;
static const lean_array_object l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "invalid `arg 0` conv tactic, application expected"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrFunN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrFunN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__0(lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "_private.Lean.Elab.Tactic.Conv.Congr.0.Lean.Elab.Tactic.Conv.mkCongrArgZeroThm"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "` conv tactic failed, cannot select argument"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalCongr___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "` conv tactic failed to create congruence theorem"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pi_congr"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 59, 165, 47, 128, 36, 68, 242)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` conv tactic failed, cannot select domain"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgForall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "forall_prop_congr_dom"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_congrArgForall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__2_value),LEAN_SCALAR_PTR_LITERAL(79, 60, 41, 113, 120, 179, 141, 84)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgForall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Elab.Tactic.Conv.congrArgForall"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgForall(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__0(lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` tactic, application has "};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = " explicit argument(s) but the index is out of bounds"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = " argument(s) but the index is out of bounds"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "` conv tactic, index is out of bounds for pi type"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` conv tactic, application or implication expected"};
static const lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgN___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgN(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalArg___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_elabArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "arg"};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 63, 45, 128, 216, 102, 81, 96)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_elabArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "argArg"};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(59, 211, 157, 2, 56, 142, 56, 136)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_elabArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_elabArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_elabArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_elabArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_elabArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_elabArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "elabArg"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 95, 76, 95, 147, 62, 85, 157)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalLhs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lhs"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalLhs___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalLhs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalLhs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalLhs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalLhs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalLhs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalLhs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 125, 121, 151, 86, 248, 18, 33)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalLhs"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(36, 180, 193, 203, 66, 121, 65, 51)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(97) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(99) << 1) | 1)),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__0_value),((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__1_value),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(97) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(97) << 1) | 1)),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__3_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__4_value),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rhs"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalRhs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalRhs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 199, 30, 64, 233, 37, 34, 201)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalRhs"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(157, 201, 21, 170, 65, 49, 26, 144)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(101) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(103) << 1) | 1)),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__0_value),((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__1_value),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(101) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(101) << 1) | 1)),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__3_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__4_value),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid `fun` conv tactic, application expected"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 22, 157, 83, 164, 254, 43, 206)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalFun"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(221, 184, 52, 9, 127, 172, 81, 46)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(131) << 1) | 1)),((lean_object*)(((size_t)(48) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(143) << 1) | 1)),((lean_object*)(((size_t)(37) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__0_value),((lean_object*)(((size_t)(48) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__1_value),((lean_object*)(((size_t)(37) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(131) << 1) | 1)),((lean_object*)(((size_t)(52) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(131) << 1) | 1)),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__3_value),((lean_object*)(((size_t)(52) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__4_value),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "failed to go inside let-declaration, type error"};
static const lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "let_body_congr"};
static const lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 115, 150, 132, 106, 100, 45, 219)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "failed to abstract let-expression, result is not type correct"};
static const lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ext"};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "`apply funext` unexpected result"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "funext"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(226, 251, 226, 140, 5, 134, 146, 130)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "invalid `ext` conv tactic, function or arrow expected"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value_aux_3),((lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 59, 213, 100, 231, 162, 190, 80)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalExt"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(185, 56, 176, 81, 52, 37, 42, 176)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(207) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(213) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__0_value),((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__1_value),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(207) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(207) << 1) | 1)),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__3_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__4_value),((lean_object*)(((size_t)(57) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0___boxed(lean_object**);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "enterArg"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value_aux_3),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(185, 39, 81, 184, 62, 123, 191, 109)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalEnter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalEnter___lam__0___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalEnter___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "enter"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 212, 211, 21, 88, 173, 115, 108)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "evalEnter"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 6, 123, 114, 206, 36, 216, 145)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalSkip___redArg(){
_start:
{
lean_object* v___x_2_; uint8_t v_tag_3_; 
v___x_2_ = lean_box(0);
v_tag_3_ = 0;
struct lean_results_1 _res = {v___x_2_, v_tag_3_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalSkip___redArg___boxed(lean_object* v_a_4_){
_start:
{
lean_object* v_res_5_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalSkip___redArg();
v_res_5_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5_, 0, _res.v0);
}
return v_res_5_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalSkip(lean_object* v_x_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalSkip___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalSkip___boxed(lean_object* v_x_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalSkip(v_x_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_x_18_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1(){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_49_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_50_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__5));
v___x_51_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8));
v___x_52_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalSkip___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_49_, v___x_50_, v___x_51_, v___x_52_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___boxed(lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1();
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3(){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__8));
v___x_84_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_83_, v___x_84_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___boxed(lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3();
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0(lean_object* v_msgData_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v___x_95_; lean_object* v_env_96_; uint8_t v___x_97_; lean_object* v_env_98_; lean_object* v___x_99_; lean_object* v_toCold_100_; lean_object* v_mctx_101_; lean_object* v_lctx_102_; lean_object* v_options_103_; lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v_tag_106_; 
v___x_95_ = lean_st_ref_get(v___y_93_);
v_env_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc_ref(v_env_96_);
lean_dec(v___x_95_);
v___x_97_ = 0;
v_env_98_ = l_Lean_Environment_setRecordingDeps(v_env_96_, v___x_97_);
v___x_99_ = lean_st_ref_get(v___y_91_);
v_toCold_100_ = lean_ctor_get(v___y_92_, 0);
v_mctx_101_ = lean_ctor_get(v___x_99_, 0);
lean_inc_ref(v_mctx_101_);
lean_dec(v___x_99_);
v_lctx_102_ = lean_ctor_get(v___y_90_, 2);
v_options_103_ = lean_ctor_get(v_toCold_100_, 2);
lean_inc_ref(v_options_103_);
lean_inc_ref(v_lctx_102_);
v___x_104_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_104_, 0, v_env_98_);
lean_ctor_set(v___x_104_, 1, v_mctx_101_);
lean_ctor_set(v___x_104_, 2, v_lctx_102_);
lean_ctor_set(v___x_104_, 3, v_options_103_);
v___x_105_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v_msgData_89_);
v_tag_106_ = 0;
struct lean_results_1 _res = {v___x_105_, v_tag_106_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0___boxed(lean_object* v_msgData_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0(v_msgData_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(lean_object* v_msg_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_ref_120_; lean_object* v___y_121_; uint8_t v___y_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
v_ref_120_ = lean_ctor_get(v___y_117_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0(v_msg_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
lean_inc(v_ref_120_);
v___x_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_123_, 0, v_ref_120_);
lean_ctor_set(v___x_123_, 1, v___y_121_);
v_tag_124_ = 1;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg___boxed(lean_object* v_msg_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v_msg_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
return v_res_131_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__0));
v___x_134_ = l_Lean_stringToMessageData(v___x_133_);
return v___x_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies(lean_object* v_mvarId_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___x_156_; lean_object* v___y_157_; uint8_t v___y_158_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___x_156_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___y_161_; uint8_t v___y_162_; 
v___x_159_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__4));
v___x_160_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_142_, v___y_157_, v___x_159_, v___x_160_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
if (v___y_162_ == 0)
{
if (lean_obj_tag(v___y_161_) == 1)
{
lean_object* v_tail_163_; 
v_tail_163_ = lean_ctor_get(v___y_161_, 1);
lean_inc(v_tail_163_);
if (lean_obj_tag(v_tail_163_) == 1)
{
lean_object* v_tail_164_; 
v_tail_164_ = lean_ctor_get(v_tail_163_, 1);
lean_inc(v_tail_164_);
if (lean_obj_tag(v_tail_164_) == 1)
{
lean_object* v_tail_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_190_; 
v_tail_165_ = lean_ctor_get(v_tail_164_, 1);
v_isSharedCheck_190_ = !lean_is_exclusive(v_tail_164_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; 
v_unused_191_ = lean_ctor_get(v_tail_164_, 0);
lean_dec(v_unused_191_);
v___x_167_ = v_tail_164_;
v_isShared_168_ = v_isSharedCheck_190_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_tail_165_);
lean_dec(v_tail_164_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_190_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
if (lean_obj_tag(v_tail_165_) == 1)
{
lean_object* v_tail_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_188_; 
v_tail_169_ = lean_ctor_get(v_tail_165_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v_tail_165_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; 
v_unused_189_ = lean_ctor_get(v_tail_165_, 0);
lean_dec(v_unused_189_);
v___x_171_ = v_tail_165_;
v_isShared_172_ = v_isSharedCheck_188_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_tail_169_);
lean_dec(v_tail_165_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_188_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
if (lean_obj_tag(v_tail_169_) == 0)
{
lean_object* v_head_173_; lean_object* v_head_174_; lean_object* v___y_175_; uint8_t v___y_176_; 
v_head_173_ = lean_ctor_get(v___y_161_, 0);
lean_inc(v_head_173_);
lean_dec_ref_known(v___y_161_, 2);
v_head_174_ = lean_ctor_get(v_tail_163_, 0);
lean_inc(v_head_174_);
lean_dec_ref_known(v_tail_163_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_markAsConvGoal(v_head_173_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
if (v___y_176_ == 0)
{
lean_object* v___y_177_; uint8_t v___y_178_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_markAsConvGoal(v_head_174_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v___y_177_ = _res.v0;
v___y_178_ = _res.v1;
}
if (v___y_178_ == 0)
{
lean_object* v___x_180_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 0, v___y_177_);
v___x_180_ = v___x_171_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___y_177_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_tail_169_);
v___x_180_ = v_reuseFailAlloc_185_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_object* v___x_182_; 
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v___x_180_);
lean_ctor_set(v___x_167_, 0, v___y_175_);
v___x_182_ = v___x_167_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___y_175_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___x_180_);
v___x_182_ = v_reuseFailAlloc_184_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
uint8_t v_tag_183_; 
v_tag_183_ = 0;
struct lean_results_1 _res = {v___x_182_, v_tag_183_};
return _res;
}
}
}
else
{
uint8_t v_tag_186_; 
lean_dec(v___y_175_);
lean_del_object(v___x_171_);
lean_del_object(v___x_167_);
v_tag_186_ = 1;
struct lean_results_1 _res = {v___y_177_, v_tag_186_};
return _res;
}
}
else
{
uint8_t v_tag_187_; 
lean_dec(v_head_174_);
lean_del_object(v___x_171_);
lean_del_object(v___x_167_);
v_tag_187_ = 1;
struct lean_results_1 _res = {v___y_175_, v_tag_187_};
return _res;
}
}
else
{
lean_del_object(v___x_171_);
lean_dec(v_tail_169_);
lean_del_object(v___x_167_);
lean_dec_ref_known(v_tail_163_, 2);
lean_dec_ref_known(v___y_161_, 2);
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
goto v___jp_148_;
}
}
}
else
{
lean_del_object(v___x_167_);
lean_dec(v_tail_165_);
lean_dec_ref_known(v_tail_163_, 2);
lean_dec_ref_known(v___y_161_, 2);
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
goto v___jp_148_;
}
}
}
else
{
lean_dec(v_tail_164_);
lean_dec_ref_known(v_tail_163_, 2);
lean_dec_ref_known(v___y_161_, 2);
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
goto v___jp_148_;
}
}
else
{
lean_dec_ref_known(v___y_161_, 2);
lean_dec(v_tail_163_);
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
goto v___jp_148_;
}
}
else
{
lean_dec(v___y_161_);
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
goto v___jp_148_;
}
}
else
{
struct lean_results_1 _res = {v___y_161_, v___y_162_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
lean_dec(v_mvarId_142_);
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_157_, v_tag_192_};
return _res;
}
v___jp_148_:
{
lean_object* v___x_153_; 
v___x_153_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_153_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___boxed(lean_object* v_mvarId_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies(v_mvarId_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0(lean_object* v_00_u03b1_200_, lean_object* v_msg_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v_msg_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___boxed(lean_object* v_00_u03b1_209_, lean_object* v_msg_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0(v_00_u03b1_209_, v_msg_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
return v_res_216_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies(lean_object* v_e_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
uint8_t v___x_223_; 
v___x_223_ = l_Lean_Expr_isArrow(v_e_217_);
if (v___x_223_ == 0)
{
uint8_t v_tag_224_; lean_object* v___x_225_; 
v_tag_224_ = 0;
v___x_225_ = lean_box(v___x_223_);
struct lean_results_1 _res = {v___x_225_, v_tag_224_};
return _res;
}
else
{
lean_object* v___x_226_; lean_object* v___y_227_; uint8_t v___y_228_; 
v___x_226_ = l_Lean_Expr_bindingDomain_x21(v_e_217_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_226_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v___y_227_ = _res.v0;
v___y_228_ = _res.v1;
}
if (v___y_228_ == 0)
{
uint8_t v___x_229_; 
v___x_229_ = lean_unbox(v___y_227_);
if (v___x_229_ == 0)
{
struct lean_results_1 _res = {v___y_227_, v___y_228_};
return _res;
}
else
{
lean_object* v___x_230_; 
lean_dec(v___y_227_);
v___x_230_ = l_Lean_Expr_bindingBody_x21(v_e_217_);
return l_Lean_Meta_isProp(v___x_230_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
}
}
else
{
struct lean_results_1 _res = {v___y_227_, v___y_228_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies___boxed(lean_object* v_e_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies(v_e_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec_ref(v_e_233_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1(lean_object* v_msg_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___f_247_; lean_object* v___x_7187__overap_248_; lean_object* v___x_249_; 
v___f_247_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___closed__0));
v___x_7187__overap_248_ = lean_panic_fn_borrowed(v___f_247_, v_msg_241_);
lean_inc(v___y_245_);
lean_inc_ref(v___y_244_);
lean_inc(v___y_243_);
lean_inc_ref(v___y_242_);
v___x_249_ = lean_apply_5(v___x_7187__overap_248_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_249_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_249_);
lean_dec_ref(v___x_249_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___boxed(lean_object* v_msg_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1(v_msg_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1(lean_object* v___x_257_, lean_object* v_fst_258_, lean_object* v_fst_259_, lean_object* v_fst_260_, lean_object* v_snd_261_, lean_object* v_tag_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___y_268_; uint8_t v___y_269_; 
lean_inc_ref(v___x_257_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v___x_257_, v_tag_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v_fst_270_; lean_object* v_snd_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_287_; 
v_fst_270_ = lean_ctor_get(v___y_268_, 0);
v_snd_271_ = lean_ctor_get(v___y_268_, 1);
v_isSharedCheck_287_ = !lean_is_exclusive(v___y_268_);
if (v_isSharedCheck_287_ == 0)
{
v___x_273_ = v___y_268_;
v_isShared_274_ = v_isSharedCheck_287_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_snd_271_);
lean_inc(v_fst_270_);
lean_dec(v___y_268_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_287_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
lean_inc(v_fst_270_);
v___x_275_ = l_Lean_Expr_app___override(v_fst_258_, v_fst_270_);
lean_inc(v_snd_271_);
v___x_276_ = l_Lean_mkApp3(v_fst_259_, v___x_257_, v_fst_270_, v_snd_271_);
v___x_277_ = l_Lean_Expr_mvarId_x21(v_snd_271_);
lean_dec(v_snd_271_);
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
v___x_279_ = lean_array_push(v_fst_260_, v___x_278_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 1, v_snd_261_);
lean_ctor_set(v___x_273_, 0, v___x_279_);
v___x_281_ = v___x_273_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_snd_261_);
v___x_281_ = v_reuseFailAlloc_286_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v_tag_285_; 
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_276_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_275_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_284_, 0, v___x_283_);
v_tag_285_ = 0;
struct lean_results_1 _res = {v___x_284_, v_tag_285_};
return _res;
}
}
}
else
{
uint8_t v_tag_288_; 
lean_dec(v_snd_261_);
lean_dec(v_fst_260_);
lean_dec(v_fst_259_);
lean_dec(v_fst_258_);
lean_dec_ref(v___x_257_);
v_tag_288_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1___boxed(lean_object* v___x_289_, lean_object* v_fst_290_, lean_object* v_fst_291_, lean_object* v_fst_292_, lean_object* v_snd_293_, lean_object* v_tag_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1(v___x_289_, v_fst_290_, v_fst_291_, v_fst_292_, v_snd_293_, v_tag_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
return v_res_300_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_304_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2));
v___x_305_ = lean_unsigned_to_nat(30u);
v___x_306_ = lean_unsigned_to_nat(68u);
v___x_307_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__1));
v___x_308_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0));
v___x_309_ = l_mkPanicMessageWithDecl(v___x_308_, v___x_307_, v___x_306_, v___x_305_, v___x_304_);
return v___x_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0(lean_object* v_fst_310_, lean_object* v_snd_311_, lean_object* v_fst_312_, lean_object* v_fst_313_, lean_object* v_00___314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v___x_320_; lean_object* v___y_321_; uint8_t v___y_322_; 
v___x_320_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1(v___x_320_, v___y_315_, v___y_316_, v___y_317_, v___y_318_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
if (v___y_322_ == 0)
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v_tag_327_; 
lean_dec(v___y_321_);
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v_fst_310_);
lean_ctor_set(v___x_323_, 1, v_snd_311_);
v___x_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_324_, 0, v_fst_312_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
v___x_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_325_, 0, v_fst_313_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
v_tag_327_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_327_};
return _res;
}
else
{
uint8_t v_tag_328_; 
lean_dec(v_fst_313_);
lean_dec(v_fst_312_);
lean_dec(v_snd_311_);
lean_dec(v_fst_310_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___y_321_, v_tag_328_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___boxed(lean_object* v_fst_329_, lean_object* v_snd_330_, lean_object* v_fst_331_, lean_object* v_fst_332_, lean_object* v_00___333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0(v_fst_329_, v_snd_330_, v_fst_331_, v_fst_332_, v_00___333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg(lean_object* v_upperBound_340_, lean_object* v_args_341_, uint8_t v_nameSubgoals_342_, lean_object* v_origTag_343_, lean_object* v_a_344_, lean_object* v___x_345_, uint8_t v_addImplicitArgs_346_, lean_object* v_a_347_, lean_object* v_b_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_a_355_; lean_object* v___y_361_; uint8_t v___x_368_; 
v___x_368_ = lean_nat_dec_lt(v_a_347_, v_upperBound_340_);
if (v___x_368_ == 0)
{
uint8_t v_tag_369_; 
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_tag_369_ = 0;
struct lean_results_1 _res = {v_b_348_, v_tag_369_};
return _res;
}
else
{
lean_object* v_snd_370_; lean_object* v_snd_371_; lean_object* v_fst_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_487_; 
v_snd_370_ = lean_ctor_get(v_b_348_, 1);
lean_inc(v_snd_370_);
v_snd_371_ = lean_ctor_get(v_snd_370_, 1);
lean_inc(v_snd_371_);
v_fst_372_ = lean_ctor_get(v_b_348_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v_b_348_);
if (v_isSharedCheck_487_ == 0)
{
lean_object* v_unused_488_; 
v_unused_488_ = lean_ctor_get(v_b_348_, 1);
lean_dec(v_unused_488_);
v___x_374_ = v_b_348_;
v_isShared_375_ = v_isSharedCheck_487_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_fst_372_);
lean_dec(v_b_348_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_487_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v_fst_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_485_; 
v_fst_376_ = lean_ctor_get(v_snd_370_, 0);
v_isSharedCheck_485_ = !lean_is_exclusive(v_snd_370_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; 
v_unused_486_ = lean_ctor_get(v_snd_370_, 1);
lean_dec(v_unused_486_);
v___x_378_ = v_snd_370_;
v_isShared_379_ = v_isSharedCheck_485_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_fst_376_);
lean_dec(v_snd_370_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_485_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v_fst_380_; lean_object* v_snd_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_484_; 
v_fst_380_ = lean_ctor_get(v_snd_371_, 0);
v_snd_381_ = lean_ctor_get(v_snd_371_, 1);
v_isSharedCheck_484_ = !lean_is_exclusive(v_snd_371_);
if (v_isSharedCheck_484_ == 0)
{
v___x_383_ = v_snd_371_;
v_isShared_384_ = v_isSharedCheck_484_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_snd_381_);
lean_inc(v_fst_380_);
lean_dec(v_snd_371_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_484_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v_paramInfo_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v_paramInfo_385_ = lean_ctor_get(v_a_344_, 0);
v___x_386_ = l_Lean_instInhabitedExpr;
v___x_387_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_388_ = lean_array_get_borrowed(v___x_386_, v_args_341_, v_a_347_);
v___x_389_ = lean_array_get_borrowed(v___x_387_, v_paramInfo_385_, v_a_347_);
v___x_390_ = lean_array_fget_borrowed(v___x_345_, v_a_347_);
v___x_391_ = lean_unbox(v___x_390_);
switch(v___x_391_)
{
case 1:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
lean_del_object(v___x_383_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
v___x_392_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0(v_fst_380_, v_snd_381_, v_fst_376_, v_fst_372_, v___x_392_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___x_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_393_, 0, _res.v0);
}
v___y_361_ = v___x_393_;
goto v___jp_360_;
}
case 2:
{
if (v_addImplicitArgs_346_ == 0)
{
uint8_t v___x_407_; 
v___x_407_ = l_Lean_Meta_ParamInfo_isExplicit(v___x_389_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
lean_inc_n(v___x_388_, 2);
v___x_408_ = l_Lean_Expr_app___override(v_fst_372_, v___x_388_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_388_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___x_413_; 
lean_inc_n(v___x_388_, 2);
v___x_411_ = l_Lean_mkApp3(v_fst_376_, v___x_388_, v___x_388_, v___y_409_);
if (v_isShared_384_ == 0)
{
v___x_413_ = v___x_383_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_fst_380_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_snd_381_);
v___x_413_ = v_reuseFailAlloc_420_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
lean_object* v___x_415_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_413_);
lean_ctor_set(v___x_378_, 0, v___x_411_);
v___x_415_ = v___x_378_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_411_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v___x_413_);
v___x_415_ = v_reuseFailAlloc_419_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_417_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 1, v___x_415_);
lean_ctor_set(v___x_374_, 0, v___x_408_);
v___x_417_ = v___x_374_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_408_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v___x_415_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
v_a_355_ = v___x_417_;
goto v___jp_354_;
}
}
}
}
else
{
uint8_t v_tag_421_; 
lean_dec_ref(v___x_408_);
lean_del_object(v___x_383_);
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_del_object(v___x_378_);
lean_dec(v_fst_376_);
lean_del_object(v___x_374_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_421_};
return _res;
}
}
else
{
lean_del_object(v___x_383_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
goto v___jp_394_;
}
}
else
{
lean_del_object(v___x_383_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
goto v___jp_394_;
}
v___jp_394_:
{
if (v_nameSubgoals_342_ == 0)
{
lean_object* v___x_395_; 
lean_inc(v_origTag_343_);
lean_inc(v___x_388_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1(v___x_388_, v_fst_372_, v_fst_376_, v_fst_380_, v_snd_381_, v_origTag_343_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___x_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_395_, 0, _res.v0);
}
v___y_361_ = v___x_395_;
goto v___jp_360_;
}
else
{
lean_object* v___x_396_; 
lean_inc(v_fst_376_);
v___x_396_ = lean_infer_type(v_fst_376_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
if (lean_ptr_tag(v___x_396_) == 0)
{
lean_object* v_a_397_; lean_object* v___x_398_; 
v_a_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_396_, 1);
v___x_398_ = lean_whnf(v_a_397_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
if (lean_ptr_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___x_398_, 1);
v___x_400_ = l_Lean_Expr_bindingName_x21(v_a_399_);
lean_dec(v_a_399_);
lean_inc(v_origTag_343_);
v___x_401_ = l_Lean_Meta_appendTag(v_origTag_343_, v___x_400_);
lean_dec(v___x_400_);
lean_inc(v___x_388_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__1(v___x_388_, v_fst_372_, v_fst_376_, v_fst_380_, v_snd_381_, v___x_401_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___x_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_402_, 0, _res.v0);
}
v___y_361_ = v___x_402_;
goto v___jp_360_;
}
else
{
lean_object* v_a_403_; uint8_t v_tag_404_; 
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_dec(v_fst_376_);
lean_dec(v_fst_372_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_403_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_398_, 1);
v_tag_404_ = 1;
struct lean_results_1 _res = {v_a_403_, v_tag_404_};
return _res;
}
}
else
{
lean_object* v_a_405_; uint8_t v_tag_406_; 
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_dec(v_fst_376_);
lean_dec(v_fst_372_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_405_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_396_, 1);
v_tag_406_ = 1;
struct lean_results_1 _res = {v_a_405_, v_tag_406_};
return _res;
}
}
}
}
case 4:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
lean_del_object(v___x_383_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
v___x_422_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0(v_fst_380_, v_snd_381_, v_fst_376_, v_fst_372_, v___x_422_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___x_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_423_, 0, _res.v0);
}
v___y_361_ = v___x_423_;
goto v___jp_360_;
}
case 5:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
lean_inc(v___x_388_);
v___x_424_ = l_Lean_Expr_app___override(v_fst_376_, v___x_388_);
lean_inc_ref(v___x_424_);
v___x_425_ = lean_infer_type(v___x_424_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
if (lean_ptr_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_463_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_463_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_463_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_463_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; 
v___x_430_ = lean_whnf(v_a_426_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
if (lean_ptr_tag(v___x_430_) == 0)
{
lean_object* v_a_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_460_; 
v_a_431_ = lean_ctor_get(v___x_430_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_460_ == 0)
{
v___x_433_ = v___x_430_;
v_isShared_434_ = v_isSharedCheck_460_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_a_431_);
lean_dec(v___x_430_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_460_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_437_; 
v___x_435_ = l_Lean_Expr_bindingDomain_x21(v_a_431_);
lean_dec(v_a_431_);
if (v_isShared_434_ == 0)
{
lean_ctor_set_tag(v___x_433_, 1);
lean_ctor_set(v___x_433_, 0, v___x_435_);
v___x_437_ = v___x_433_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_435_);
v___x_437_ = v_reuseFailAlloc_459_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_438_ = 0;
v___x_439_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_437_, v___x_438_, v___x_439_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
lean_inc_n(v___y_440_, 2);
v___x_442_ = l_Lean_Expr_app___override(v_fst_372_, v___y_440_);
v___x_443_ = l_Lean_Expr_app___override(v___x_424_, v___y_440_);
v___x_444_ = l_Lean_Expr_mvarId_x21(v___y_440_);
lean_dec(v___y_440_);
if (v_isShared_429_ == 0)
{
lean_ctor_set_tag(v___x_428_, 1);
lean_ctor_set(v___x_428_, 0, v___x_444_);
v___x_446_ = v___x_428_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_444_);
v___x_446_ = v_reuseFailAlloc_457_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_447_ = lean_array_push(v_snd_381_, v___x_446_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 1, v___x_447_);
v___x_449_ = v___x_383_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_fst_380_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v___x_447_);
v___x_449_ = v_reuseFailAlloc_456_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_449_);
lean_ctor_set(v___x_378_, 0, v___x_443_);
v___x_451_ = v___x_378_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_455_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_453_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 1, v___x_451_);
lean_ctor_set(v___x_374_, 0, v___x_442_);
v___x_453_ = v___x_374_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v___x_442_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_451_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
v_a_355_ = v___x_453_;
goto v___jp_354_;
}
}
}
}
}
else
{
uint8_t v_tag_458_; 
lean_del_object(v___x_428_);
lean_dec_ref(v___x_424_);
lean_del_object(v___x_383_);
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
lean_dec(v_fst_372_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_tag_458_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_458_};
return _res;
}
}
}
}
else
{
lean_object* v_a_461_; uint8_t v_tag_462_; 
lean_del_object(v___x_428_);
lean_dec_ref(v___x_424_);
lean_del_object(v___x_383_);
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
lean_dec(v_fst_372_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_461_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_a_461_);
lean_dec_ref_known(v___x_430_, 1);
v_tag_462_ = 1;
struct lean_results_1 _res = {v_a_461_, v_tag_462_};
return _res;
}
}
}
else
{
lean_object* v_a_464_; uint8_t v_tag_465_; 
lean_dec_ref(v___x_424_);
lean_del_object(v___x_383_);
lean_dec(v_snd_381_);
lean_dec(v_fst_380_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
lean_dec(v_fst_372_);
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_464_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_464_);
lean_dec_ref_known(v___x_425_, 1);
v_tag_465_ = 1;
struct lean_results_1 _res = {v_a_464_, v_tag_465_};
return _res;
}
}
default: 
{
lean_object* v___x_466_; lean_object* v___x_467_; 
lean_inc_n(v___x_388_, 2);
v___x_466_ = l_Lean_Expr_app___override(v_fst_372_, v___x_388_);
v___x_467_ = l_Lean_Expr_app___override(v_fst_376_, v___x_388_);
if (v_addImplicitArgs_346_ == 0)
{
uint8_t v___x_480_; 
v___x_480_ = l_Lean_Meta_ParamInfo_isExplicit(v___x_389_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
lean_del_object(v___x_383_);
lean_del_object(v___x_378_);
lean_del_object(v___x_374_);
v___x_481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_481_, 0, v_fst_380_);
lean_ctor_set(v___x_481_, 1, v_snd_381_);
v___x_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_467_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_466_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
v_a_355_ = v___x_483_;
goto v___jp_354_;
}
else
{
goto v___jp_468_;
}
}
else
{
goto v___jp_468_;
}
v___jp_468_:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
v___x_469_ = lean_box(0);
v___x_470_ = lean_array_push(v_fst_380_, v___x_469_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 0, v___x_470_);
v___x_472_ = v___x_383_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_470_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_snd_381_);
v___x_472_ = v_reuseFailAlloc_479_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_474_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_472_);
lean_ctor_set(v___x_378_, 0, v___x_467_);
v___x_474_ = v___x_378_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v___x_472_);
v___x_474_ = v_reuseFailAlloc_478_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
lean_object* v___x_476_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 1, v___x_474_);
lean_ctor_set(v___x_374_, 0, v___x_466_);
v___x_476_ = v___x_374_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___x_474_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
v_a_355_ = v___x_476_;
goto v___jp_354_;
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
v___jp_354_:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_nat_add(v_a_347_, v___x_356_);
lean_dec(v_a_347_);
v_a_347_ = v___x_357_;
v_b_348_ = v_a_355_;
goto _start;
}
v___jp_360_:
{
if (lean_ptr_tag(v___y_361_) == 0)
{
lean_object* v_a_362_; 
v_a_362_ = lean_ctor_get(v___y_361_, 0);
lean_inc(v_a_362_);
lean_dec_ref_known(v___y_361_, 1);
if (lean_obj_tag(v_a_362_) == 0)
{
lean_object* v_a_363_; uint8_t v_tag_364_; 
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_363_ = lean_ctor_get(v_a_362_, 0);
lean_inc(v_a_363_);
lean_dec_ref_known(v_a_362_, 1);
v_tag_364_ = 0;
struct lean_results_1 _res = {v_a_363_, v_tag_364_};
return _res;
}
else
{
lean_object* v_a_365_; 
v_a_365_ = lean_ctor_get(v_a_362_, 0);
lean_inc(v_a_365_);
lean_dec_ref_known(v_a_362_, 1);
v_a_355_ = v_a_365_;
goto v___jp_354_;
}
}
else
{
lean_object* v_a_366_; uint8_t v_tag_367_; 
lean_dec(v_a_347_);
lean_dec(v_origTag_343_);
v_a_366_ = lean_ctor_get(v___y_361_, 0);
lean_inc(v_a_366_);
lean_dec_ref_known(v___y_361_, 1);
v_tag_367_ = 1;
struct lean_results_1 _res = {v_a_366_, v_tag_367_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___boxed(lean_object* v_upperBound_489_, lean_object* v_args_490_, lean_object* v_nameSubgoals_491_, lean_object* v_origTag_492_, lean_object* v_a_493_, lean_object* v___x_494_, lean_object* v_addImplicitArgs_495_, lean_object* v_a_496_, lean_object* v_b_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
uint8_t v_nameSubgoals_boxed_503_; uint8_t v_addImplicitArgs_boxed_504_; lean_object* v_res_505_; 
v_nameSubgoals_boxed_503_ = lean_unbox(v_nameSubgoals_491_);
v_addImplicitArgs_boxed_504_ = lean_unbox(v_addImplicitArgs_495_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg(v_upperBound_489_, v_args_490_, v_nameSubgoals_boxed_503_, v_origTag_492_, v_a_493_, v___x_494_, v_addImplicitArgs_boxed_504_, v_a_496_, v_b_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec_ref(v___x_494_);
lean_dec_ref(v_a_493_);
lean_dec_ref(v_args_490_);
lean_dec(v_upperBound_489_);
return v_res_505_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(lean_object* v_a_506_, lean_object* v_b_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
lean_object* v_array_513_; lean_object* v_start_514_; lean_object* v_stop_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_531_; 
v_array_513_ = lean_ctor_get(v_a_506_, 0);
v_start_514_ = lean_ctor_get(v_a_506_, 1);
v_stop_515_ = lean_ctor_get(v_a_506_, 2);
v_isSharedCheck_531_ = !lean_is_exclusive(v_a_506_);
if (v_isSharedCheck_531_ == 0)
{
v___x_517_ = v_a_506_;
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_stop_515_);
lean_inc(v_start_514_);
lean_inc(v_array_513_);
lean_dec(v_a_506_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
uint8_t v___x_519_; 
v___x_519_ = lean_nat_dec_lt(v_start_514_, v_stop_515_);
if (v___x_519_ == 0)
{
uint8_t v_tag_520_; 
lean_del_object(v___x_517_);
lean_dec(v_stop_515_);
lean_dec(v_start_514_);
lean_dec_ref(v_array_513_);
v_tag_520_ = 0;
struct lean_results_1 _res = {v_b_507_, v_tag_520_};
return _res;
}
else
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_521_ = lean_unsigned_to_nat(1u);
v___x_522_ = lean_nat_add(v_start_514_, v___x_521_);
lean_inc_ref(v_array_513_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 1, v___x_522_);
v___x_524_ = v___x_517_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_array_513_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v_stop_515_);
v___x_524_ = v_reuseFailAlloc_530_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; lean_object* v___y_526_; uint8_t v___y_527_; 
v___x_525_ = lean_array_fget(v_array_513_, v_start_514_);
lean_dec(v_start_514_);
lean_dec_ref(v_array_513_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_b_507_, v___x_525_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
if (v___y_527_ == 0)
{
v_a_506_ = v___x_524_;
v_b_507_ = v___y_526_;
goto _start;
}
else
{
lean_dec_ref(v___x_524_);
struct lean_results_1 _res = {v___y_526_, v___y_527_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg___boxed(lean_object* v_a_532_, lean_object* v_b_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(v_a_532_, v_b_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
return v_res_539_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3(void){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_545_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__2));
v___x_546_ = l_Lean_stringToMessageData(v___x_545_);
return v___x_546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm(lean_object* v_origTag_547_, lean_object* v_f_548_, lean_object* v_args_549_, uint8_t v_addImplicitArgs_550_, uint8_t v_nameSubgoals_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_proof_558_; lean_object* v_mvarIdsNew_559_; lean_object* v_mvarIdsNewInsts_560_; lean_object* v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
v___x_564_ = lean_array_get_size(v_args_549_);
lean_inc_ref(v_f_548_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_548_, v___x_564_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; 
lean_inc_ref(v_f_548_);
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKinds(v_f_548_, v___y_565_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
uint8_t v___x_569_; lean_object* v___y_570_; uint8_t v___y_571_; 
v___x_569_ = 0;
lean_inc(v___y_565_);
lean_inc_ref(v_f_548_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpCore_x3f(v_f_548_, v___y_565_, v___y_567_, v___x_569_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
if (lean_obj_tag(v___y_570_) == 1)
{
lean_object* v_val_572_; lean_object* v_proof_573_; lean_object* v_argKinds_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___y_580_; uint8_t v___y_581_; 
v_val_572_ = lean_ctor_get(v___y_570_, 0);
lean_inc(v_val_572_);
lean_dec_ref_known(v___y_570_, 1);
v_proof_573_ = lean_ctor_get(v_val_572_, 1);
lean_inc_ref(v_proof_573_);
v_argKinds_574_ = lean_ctor_get(v_val_572_, 2);
lean_inc_ref(v_argKinds_574_);
lean_dec(v_val_572_);
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = lean_array_get_size(v_argKinds_574_);
v___x_577_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__1));
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v_proof_573_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___x_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_579_, 0, v_f_548_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
lean_inc(v_origTag_547_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg(v___x_576_, v_args_549_, v_nameSubgoals_551_, v_origTag_547_, v___y_565_, v_argKinds_574_, v_addImplicitArgs_550_, v___x_575_, v___x_579_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
lean_dec_ref(v_argKinds_574_);
if (v___y_581_ == 0)
{
lean_object* v_snd_582_; lean_object* v_snd_583_; lean_object* v_fst_584_; lean_object* v_fst_585_; lean_object* v_fst_586_; lean_object* v_snd_587_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v_lower_593_; lean_object* v_upper_594_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; uint8_t v___x_618_; 
v_snd_582_ = lean_ctor_get(v___y_580_, 1);
lean_inc(v_snd_582_);
v_snd_583_ = lean_ctor_get(v_snd_582_, 1);
lean_inc(v_snd_583_);
v_fst_584_ = lean_ctor_get(v___y_580_, 0);
lean_inc(v_fst_584_);
lean_dec(v___y_580_);
v_fst_585_ = lean_ctor_get(v_snd_582_, 0);
lean_inc(v_fst_585_);
lean_dec(v_snd_582_);
v_fst_586_ = lean_ctor_get(v_snd_583_, 0);
lean_inc(v_fst_586_);
v_snd_587_ = lean_ctor_get(v_snd_583_, 1);
lean_inc(v_snd_587_);
lean_dec(v_snd_583_);
v___x_618_ = lean_nat_dec_lt(v___x_576_, v___x_564_);
if (v___x_618_ == 0)
{
lean_dec(v_fst_584_);
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec(v_origTag_547_);
v_proof_558_ = v_fst_585_;
v_mvarIdsNew_559_ = v_fst_586_;
v_mvarIdsNewInsts_560_ = v_snd_587_;
goto v___jp_557_;
}
else
{
uint8_t v___x_619_; 
v___x_619_ = lean_nat_dec_eq(v___x_576_, v___x_575_);
if (v___x_619_ == 0)
{
v___y_612_ = v_a_552_;
v___y_613_ = v_a_553_;
v___y_614_ = v_a_554_;
v___y_615_ = v_a_555_;
goto v___jp_611_;
}
else
{
lean_object* v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v___x_620_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_620_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
lean_dec(v___y_621_);
v___y_612_ = v_a_552_;
v___y_613_ = v_a_553_;
v___y_614_ = v_a_554_;
v___y_615_ = v_a_555_;
goto v___jp_611_;
}
else
{
uint8_t v_tag_623_; 
lean_dec(v_snd_587_);
lean_dec(v_fst_586_);
lean_dec(v_fst_585_);
lean_dec(v_fst_584_);
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec(v_origTag_547_);
v_tag_623_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_623_};
return _res;
}
}
}
v___jp_588_:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___y_597_; uint8_t v___y_598_; 
v___x_595_ = l_Array_toSubarray___redArg(v_args_549_, v_lower_593_, v_upper_594_);
lean_inc_ref(v___x_595_);
v___x_596_ = l_Subarray_copy___redArg(v___x_595_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm(v_origTag_547_, v_fst_584_, v___x_596_, v_addImplicitArgs_550_, v_nameSubgoals_551_, v___y_590_, v___y_592_, v___y_591_, v___y_589_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
lean_object* v_snd_599_; lean_object* v_fst_600_; lean_object* v_fst_601_; lean_object* v_snd_602_; lean_object* v___y_603_; uint8_t v___y_604_; 
v_snd_599_ = lean_ctor_get(v___y_597_, 1);
lean_inc(v_snd_599_);
v_fst_600_ = lean_ctor_get(v___y_597_, 0);
lean_inc(v_fst_600_);
lean_dec(v___y_597_);
v_fst_601_ = lean_ctor_get(v_snd_599_, 0);
lean_inc(v_fst_601_);
v_snd_602_ = lean_ctor_get(v_snd_599_, 1);
lean_inc(v_snd_602_);
lean_dec(v_snd_599_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(v___x_595_, v_fst_585_, v___y_590_, v___y_592_, v___y_591_, v___y_589_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
if (v___y_604_ == 0)
{
lean_object* v___y_605_; uint8_t v___y_606_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v___y_603_, v_fst_600_, v___y_590_, v___y_592_, v___y_591_, v___y_589_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = l_Array_append___redArg(v_fst_586_, v_fst_601_);
lean_dec(v_fst_601_);
v___x_608_ = l_Array_append___redArg(v_snd_587_, v_snd_602_);
lean_dec(v_snd_602_);
v_proof_558_ = v___y_605_;
v_mvarIdsNew_559_ = v___x_607_;
v_mvarIdsNewInsts_560_ = v___x_608_;
goto v___jp_557_;
}
else
{
uint8_t v_tag_609_; 
lean_dec(v_snd_602_);
lean_dec(v_fst_601_);
lean_dec(v_snd_587_);
lean_dec(v_fst_586_);
v_tag_609_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_609_};
return _res;
}
}
else
{
uint8_t v_tag_610_; 
lean_dec(v_snd_602_);
lean_dec(v_fst_601_);
lean_dec(v_fst_600_);
lean_dec(v_snd_587_);
lean_dec(v_fst_586_);
v_tag_610_ = 1;
struct lean_results_1 _res = {v___y_603_, v_tag_610_};
return _res;
}
}
else
{
lean_dec_ref(v___x_595_);
lean_dec(v_snd_587_);
lean_dec(v_fst_586_);
lean_dec(v_fst_585_);
struct lean_results_1 _res = {v___y_597_, v___y_598_};
return _res;
}
}
v___jp_611_:
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = l_Lean_Meta_FunInfo_getArity(v___y_565_);
lean_dec(v___y_565_);
v___x_617_ = lean_nat_dec_le(v___x_616_, v___x_575_);
if (v___x_617_ == 0)
{
v___y_589_ = v___y_615_;
v___y_590_ = v___y_612_;
v___y_591_ = v___y_614_;
v___y_592_ = v___y_613_;
v_lower_593_ = v___x_616_;
v_upper_594_ = v___x_564_;
goto v___jp_588_;
}
else
{
lean_dec(v___x_616_);
v___y_589_ = v___y_615_;
v___y_590_ = v___y_612_;
v___y_591_ = v___y_614_;
v___y_592_ = v___y_613_;
v_lower_593_ = v___x_575_;
v_upper_594_ = v___x_564_;
goto v___jp_588_;
}
}
}
else
{
uint8_t v_tag_624_; 
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec(v_origTag_547_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_624_};
return _res;
}
}
else
{
lean_object* v___x_625_; 
lean_dec(v___y_570_);
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec_ref(v_f_548_);
lean_dec(v_origTag_547_);
v___x_625_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___closed__3);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_625_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
}
}
else
{
uint8_t v_tag_628_; 
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec_ref(v_f_548_);
lean_dec(v_origTag_547_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_628_};
return _res;
}
}
else
{
uint8_t v_tag_629_; 
lean_dec(v___y_565_);
lean_dec_ref(v_args_549_);
lean_dec_ref(v_f_548_);
lean_dec(v_origTag_547_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_629_};
return _res;
}
}
else
{
uint8_t v_tag_630_; 
lean_dec_ref(v_args_549_);
lean_dec_ref(v_f_548_);
lean_dec(v_origTag_547_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_630_};
return _res;
}
v___jp_557_:
{
lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v_tag_563_; 
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v_mvarIdsNew_559_);
lean_ctor_set(v___x_561_, 1, v_mvarIdsNewInsts_560_);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v_proof_558_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm___boxed(lean_object* v_origTag_631_, lean_object* v_f_632_, lean_object* v_args_633_, lean_object* v_addImplicitArgs_634_, lean_object* v_nameSubgoals_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
uint8_t v_addImplicitArgs_boxed_641_; uint8_t v_nameSubgoals_boxed_642_; lean_object* v_res_643_; 
v_addImplicitArgs_boxed_641_ = lean_unbox(v_addImplicitArgs_634_);
v_nameSubgoals_boxed_642_ = lean_unbox(v_nameSubgoals_635_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm(v_origTag_631_, v_f_632_, v_args_633_, v_addImplicitArgs_boxed_641_, v_nameSubgoals_boxed_642_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v_res_643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_643_, 0, _res.v0);
}
lean_dec(v_a_639_);
lean_dec_ref(v_a_638_);
lean_dec(v_a_637_);
lean_dec_ref(v_a_636_);
return v_res_643_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0(lean_object* v_inst_644_, lean_object* v_R_645_, lean_object* v_a_646_, lean_object* v_b_647_, lean_object* v_c_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(v_a_646_, v_b_647_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___boxed(lean_object* v_inst_656_, lean_object* v_R_657_, lean_object* v_a_658_, lean_object* v_b_659_, lean_object* v_c_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0(v_inst_656_, v_R_657_, v_a_658_, v_b_659_, v_c_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
return v_res_666_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2(lean_object* v_upperBound_667_, lean_object* v_args_668_, uint8_t v_nameSubgoals_669_, lean_object* v_origTag_670_, lean_object* v_a_671_, lean_object* v___x_672_, uint8_t v_addImplicitArgs_673_, lean_object* v_inst_674_, lean_object* v_R_675_, lean_object* v_a_676_, lean_object* v_b_677_, lean_object* v_c_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg(v_upperBound_667_, v_args_668_, v_nameSubgoals_669_, v_origTag_670_, v_a_671_, v___x_672_, v_addImplicitArgs_673_, v_a_676_, v_b_677_, v___y_679_, v___y_680_, v___y_681_, v___y_682_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___boxed(lean_object** _args){
lean_object* v_upperBound_686_ = _args[0];
lean_object* v_args_687_ = _args[1];
lean_object* v_nameSubgoals_688_ = _args[2];
lean_object* v_origTag_689_ = _args[3];
lean_object* v_a_690_ = _args[4];
lean_object* v___x_691_ = _args[5];
lean_object* v_addImplicitArgs_692_ = _args[6];
lean_object* v_inst_693_ = _args[7];
lean_object* v_R_694_ = _args[8];
lean_object* v_a_695_ = _args[9];
lean_object* v_b_696_ = _args[10];
lean_object* v_c_697_ = _args[11];
lean_object* v___y_698_ = _args[12];
lean_object* v___y_699_ = _args[13];
lean_object* v___y_700_ = _args[14];
lean_object* v___y_701_ = _args[15];
lean_object* v___y_702_ = _args[16];
_start:
{
uint8_t v_nameSubgoals_boxed_703_; uint8_t v_addImplicitArgs_boxed_704_; lean_object* v_res_705_; 
v_nameSubgoals_boxed_703_ = lean_unbox(v_nameSubgoals_688_);
v_addImplicitArgs_boxed_704_ = lean_unbox(v_addImplicitArgs_692_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2(v_upperBound_686_, v_args_687_, v_nameSubgoals_boxed_703_, v_origTag_689_, v_a_690_, v___x_691_, v_addImplicitArgs_boxed_704_, v_inst_693_, v_R_694_, v_a_695_, v_b_696_, v_c_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_);
v_res_705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_705_, 0, _res.v0);
}
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec_ref(v___x_691_);
lean_dec_ref(v_a_690_);
lean_dec_ref(v_args_687_);
lean_dec(v_upperBound_686_);
return v_res_705_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1(void){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__0));
v___x_708_ = l_Lean_stringToMessageData(v___x_707_);
return v___x_708_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3(void){
_start:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__2));
v___x_711_ = l_Lean_stringToMessageData(v___x_710_);
return v___x_711_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5(void){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__4));
v___x_714_ = l_Lean_stringToMessageData(v___x_713_);
return v___x_714_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(lean_object* v_tacticName_715_, lean_object* v_rhs_716_, lean_object* v_rhs_x27_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
lean_object* v___y_723_; uint8_t v___y_724_; 
lean_inc_ref(v_rhs_x27_717_);
lean_inc_ref(v_rhs_716_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_rhs_716_, v_rhs_x27_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
uint8_t v___x_725_; 
v___x_725_ = lean_unbox(v___y_723_);
lean_dec(v___y_723_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_726_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1);
v___x_727_ = l_Lean_stringToMessageData(v_tacticName_715_);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v___x_729_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__3);
v___x_730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
v___x_731_ = l_Lean_indentExpr(v_rhs_716_);
v___x_732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_730_);
lean_ctor_set(v___x_732_, 1, v___x_731_);
v___x_733_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__5);
v___x_734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_732_);
lean_ctor_set(v___x_734_, 1, v___x_733_);
v___x_735_ = l_Lean_indentExpr(v_rhs_x27_717_);
v___x_736_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_736_, 0, v___x_734_);
lean_ctor_set(v___x_736_, 1, v___x_735_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_736_, v_a_718_, v_a_719_, v_a_720_, v_a_721_);
}
else
{
lean_object* v___x_739_; uint8_t v_tag_740_; 
lean_dec_ref(v_rhs_x27_717_);
lean_dec_ref(v_rhs_716_);
lean_dec_ref(v_tacticName_715_);
v___x_739_ = lean_box(0);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
else
{
uint8_t v_tag_741_; 
lean_dec_ref(v_rhs_x27_717_);
lean_dec_ref(v_rhs_716_);
lean_dec_ref(v_tacticName_715_);
v_tag_741_ = 1;
struct lean_results_1 _res = {v___y_723_, v_tag_741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___boxed(lean_object* v_tacticName_742_, lean_object* v_rhs_743_, lean_object* v_rhs_x27_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
lean_object* v_res_750_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v_tacticName_742_, v_rhs_743_, v_rhs_x27_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
return v_res_750_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3(void){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__2));
v___x_756_ = l_Lean_stringToMessageData(v___x_755_);
return v___x_756_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5(void){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_758_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__4));
v___x_759_ = l_Lean_stringToMessageData(v___x_758_);
return v___x_759_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(lean_object* v_tacticName_760_, lean_object* v_rhs_761_, lean_object* v_proof_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = lean_infer_type(v_proof_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_object* v_a_769_; lean_object* v___x_770_; 
v_a_769_ = lean_ctor_get(v___x_768_, 0);
lean_inc(v_a_769_);
lean_dec_ref_known(v___x_768_, 1);
v___x_770_ = lean_whnf(v_a_769_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
if (lean_ptr_tag(v___x_770_) == 0)
{
lean_object* v_a_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v_a_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_771_);
lean_dec_ref_known(v___x_770_, 1);
v___x_772_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__1));
v___x_773_ = lean_unsigned_to_nat(3u);
v___x_774_ = l_Lean_Expr_isAppOfArity(v_a_771_, v___x_772_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec(v_a_771_);
lean_dec_ref(v_rhs_761_);
v___x_775_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3);
v___x_776_ = l_Lean_stringToMessageData(v_tacticName_760_);
v___x_777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_775_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__5);
v___x_779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_779_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
}
else
{
lean_object* v___x_782_; 
v___x_782_ = l_Lean_Expr_appArg_x21(v_a_771_);
lean_dec(v_a_771_);
return l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v_tacticName_760_, v_rhs_761_, v___x_782_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
}
}
else
{
lean_object* v_a_785_; uint8_t v_tag_786_; 
lean_dec_ref(v_rhs_761_);
lean_dec_ref(v_tacticName_760_);
v_a_785_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_785_);
lean_dec_ref_known(v___x_770_, 1);
v_tag_786_ = 1;
struct lean_results_1 _res = {v_a_785_, v_tag_786_};
return _res;
}
}
else
{
lean_object* v_a_787_; uint8_t v_tag_788_; 
lean_dec_ref(v_rhs_761_);
lean_dec_ref(v_tacticName_760_);
v_a_787_ = lean_ctor_get(v___x_768_, 0);
lean_inc(v_a_787_);
lean_dec_ref_known(v___x_768_, 1);
v_tag_788_ = 1;
struct lean_results_1 _res = {v_a_787_, v_tag_788_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___boxed(lean_object* v_tacticName_789_, lean_object* v_rhs_790_, lean_object* v_proof_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(v_tacticName_789_, v_rhs_790_, v_proof_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v_a_795_);
lean_dec_ref(v_a_794_);
lean_dec(v_a_793_);
lean_dec_ref(v_a_792_);
return v_res_797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(lean_object* v_e_798_, lean_object* v___y_799_){
_start:
{
uint8_t v___x_801_; 
v___x_801_ = l_Lean_Expr_hasMVar(v_e_798_);
if (v___x_801_ == 0)
{
uint8_t v_tag_802_; 
v_tag_802_ = 0;
struct lean_results_1 _res = {v_e_798_, v_tag_802_};
return _res;
}
else
{
lean_object* v___x_803_; lean_object* v_mctx_804_; lean_object* v___x_805_; lean_object* v_fst_806_; lean_object* v_snd_807_; lean_object* v___x_808_; lean_object* v_cache_809_; lean_object* v_zetaDeltaFVarIds_810_; lean_object* v_postponed_811_; lean_object* v_diag_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_821_; 
v___x_803_ = lean_st_ref_get(v___y_799_);
v_mctx_804_ = lean_ctor_get(v___x_803_, 0);
lean_inc_ref(v_mctx_804_);
lean_dec(v___x_803_);
v___x_805_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_798_, v_mctx_804_);
v_fst_806_ = lean_ctor_get(v___x_805_, 0);
lean_inc(v_fst_806_);
v_snd_807_ = lean_ctor_get(v___x_805_, 1);
lean_inc(v_snd_807_);
lean_dec_ref(v___x_805_);
v___x_808_ = lean_st_ref_take(v___y_799_);
v_cache_809_ = lean_ctor_get(v___x_808_, 1);
v_zetaDeltaFVarIds_810_ = lean_ctor_get(v___x_808_, 2);
v_postponed_811_ = lean_ctor_get(v___x_808_, 3);
v_diag_812_ = lean_ctor_get(v___x_808_, 4);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; 
v_unused_822_ = lean_ctor_get(v___x_808_, 0);
lean_dec(v_unused_822_);
v___x_814_ = v___x_808_;
v_isShared_815_ = v_isSharedCheck_821_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_diag_812_);
lean_inc(v_postponed_811_);
lean_inc(v_zetaDeltaFVarIds_810_);
lean_inc(v_cache_809_);
lean_dec(v___x_808_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_821_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_817_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 0, v_snd_807_);
v___x_817_ = v___x_814_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_snd_807_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_cache_809_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_zetaDeltaFVarIds_810_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v_postponed_811_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_diag_812_);
v___x_817_ = v_reuseFailAlloc_820_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_object* v___x_818_; uint8_t v_tag_819_; 
v___x_818_ = lean_st_ref_put(v___y_799_, v___x_817_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v_fst_806_, v_tag_819_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg___boxed(lean_object* v_e_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_e_823_, v___y_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v___y_824_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0(lean_object* v_e_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_e_827_, v___y_829_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___boxed(lean_object* v_e_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_){
_start:
{
lean_object* v_res_841_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0(v_e_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_);
v_res_841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_841_, 0, _res.v0);
}
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
return v_res_841_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(lean_object* v_mvarId_842_, lean_object* v_x_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v___y_849_; uint8_t v___y_850_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_842_, v_x_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
if (v___y_850_ == 0)
{
uint8_t v_tag_851_; 
v_tag_851_ = 0;
struct lean_results_1 _res = {v___y_849_, v_tag_851_};
return _res;
}
else
{
uint8_t v_tag_852_; 
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_849_, v_tag_852_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg___boxed(lean_object* v_mvarId_853_, lean_object* v_x_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_853_, v_x_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3(lean_object* v_00_u03b1_861_, lean_object* v_mvarId_862_, lean_object* v_x_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_862_, v_x_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___boxed(lean_object* v_00_u03b1_871_, lean_object* v_mvarId_872_, lean_object* v_x_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3(v_00_u03b1_871_, v_mvarId_872_, v_x_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Conv_congr_spec__2(lean_object* v_a_880_, lean_object* v_a_881_){
_start:
{
if (!lean_is_scalar(v_a_880_))
{
lean_object* v_head_883_; lean_object* v_tail_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_893_; 
v_head_883_ = lean_ctor_get(v_a_880_, 0);
v_tail_884_ = lean_ctor_get(v_a_880_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v_a_880_);
if (v_isSharedCheck_893_ == 0)
{
v___x_886_ = v_a_880_;
v_isShared_887_ = v_isSharedCheck_893_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_tail_884_);
lean_inc(v_head_883_);
lean_dec(v_a_880_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_893_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_888_; lean_object* v___x_890_; 
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v_head_883_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 1, v_a_881_);
lean_ctor_set(v___x_886_, 0, v___x_888_);
v___x_890_ = v___x_886_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_a_881_);
v___x_890_ = v_reuseFailAlloc_892_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
v_a_880_ = v_tail_884_;
v_a_881_ = v___x_890_;
goto _start;
}
}
}
else
{
lean_object* v___x_882_; 
v___x_882_ = l_List_reverse___redArg(v_a_881_);
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6___redArg(lean_object* v_x_894_, lean_object* v_x_895_, lean_object* v_x_896_, lean_object* v_x_897_){
_start:
{
lean_object* v_ks_898_; lean_object* v_vs_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_923_; 
v_ks_898_ = lean_ctor_get(v_x_894_, 0);
v_vs_899_ = lean_ctor_get(v_x_894_, 1);
v_isSharedCheck_923_ = !lean_is_exclusive(v_x_894_);
if (v_isSharedCheck_923_ == 0)
{
v___x_901_ = v_x_894_;
v_isShared_902_ = v_isSharedCheck_923_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_vs_899_);
lean_inc(v_ks_898_);
lean_dec(v_x_894_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_923_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = lean_array_get_size(v_ks_898_);
v___x_904_ = lean_nat_dec_lt(v_x_895_, v___x_903_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_908_; 
lean_dec(v_x_895_);
v___x_905_ = lean_array_push(v_ks_898_, v_x_896_);
v___x_906_ = lean_array_push(v_vs_899_, v_x_897_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_906_);
lean_ctor_set(v___x_901_, 0, v___x_905_);
v___x_908_ = v___x_901_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___x_906_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
else
{
lean_object* v_k_x27_910_; uint8_t v___x_911_; 
v_k_x27_910_ = lean_array_fget_borrowed(v_ks_898_, v_x_895_);
v___x_911_ = l_Lean_instBEqMVarId_beq(v_x_896_, v_k_x27_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_913_; 
if (v_isShared_902_ == 0)
{
v___x_913_ = v___x_901_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_ks_898_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_vs_899_);
v___x_913_ = v_reuseFailAlloc_917_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_914_ = lean_unsigned_to_nat(1u);
v___x_915_ = lean_nat_add(v_x_895_, v___x_914_);
lean_dec(v_x_895_);
v_x_894_ = v___x_913_;
v_x_895_ = v___x_915_;
goto _start;
}
}
else
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
v___x_918_ = lean_array_fset(v_ks_898_, v_x_895_, v_x_896_);
v___x_919_ = lean_array_fset(v_vs_899_, v_x_895_, v_x_897_);
lean_dec(v_x_895_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_919_);
lean_ctor_set(v___x_901_, 0, v___x_918_);
v___x_921_ = v___x_901_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5___redArg(lean_object* v_n_924_, lean_object* v_k_925_, lean_object* v_v_926_){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_unsigned_to_nat(0u);
v___x_928_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6___redArg(v_n_924_, v___x_927_, v_k_925_, v_v_926_);
return v___x_928_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_929_; 
v___x_929_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(lean_object* v_x_930_, size_t v_x_931_, size_t v_x_932_, lean_object* v_x_933_, lean_object* v_x_934_){
_start:
{
if (lean_ptr_tag(v_x_930_) == 0)
{
lean_object* v_es_935_; size_t v___x_936_; size_t v___x_937_; lean_object* v_j_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v_es_935_ = lean_ctor_get(v_x_930_, 0);
v___x_936_ = ((size_t)31ULL);
v___x_937_ = lean_usize_land(v_x_931_, v___x_936_);
v_j_938_ = lean_usize_to_nat(v___x_937_);
v___x_939_ = lean_array_get_size(v_es_935_);
v___x_940_ = lean_nat_dec_lt(v_j_938_, v___x_939_);
if (v___x_940_ == 0)
{
lean_dec(v_j_938_);
lean_dec(v_x_934_);
lean_dec(v_x_933_);
return v_x_930_;
}
else
{
lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_980_; 
lean_inc_ref(v_es_935_);
v_isSharedCheck_980_ = !lean_is_exclusive(v_x_930_);
if (v_isSharedCheck_980_ == 0)
{
lean_object* v_unused_981_; 
v_unused_981_ = lean_ctor_get(v_x_930_, 0);
lean_dec(v_unused_981_);
v___x_942_ = v_x_930_;
v_isShared_943_ = v_isSharedCheck_980_;
goto v_resetjp_941_;
}
else
{
lean_dec(v_x_930_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_980_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v_xs_944_; lean_object* v_v_945_; lean_object* v___x_946_; lean_object* v_xs_x27_947_; lean_object* v___y_949_; 
v_xs_944_ = lean_ensure_exclusive_array(v_es_935_);
v_v_945_ = lean_array_fget_borrowed(v_xs_944_, v_j_938_);
v___x_946_ = lean_box(0);
v_xs_x27_947_ = lean_array_fset_exclusive_no_dec(v_xs_944_, v_j_938_, v___x_946_);
switch(lean_obj_tag(v_v_945_))
{
case 0:
{
lean_object* v_key_954_; lean_object* v_val_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_965_; 
v_key_954_ = lean_ctor_get(v_v_945_, 0);
v_val_955_ = lean_ctor_get(v_v_945_, 1);
v_isSharedCheck_965_ = !lean_is_exclusive(v_v_945_);
if (v_isSharedCheck_965_ == 0)
{
v___x_957_ = v_v_945_;
v_isShared_958_ = v_isSharedCheck_965_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_val_955_);
lean_inc(v_key_954_);
lean_dec(v_v_945_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_965_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
uint8_t v___x_959_; 
v___x_959_ = l_Lean_instBEqMVarId_beq(v_x_933_, v_key_954_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; 
lean_del_object(v___x_957_);
v___x_960_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_954_, v_val_955_, v_x_933_, v_x_934_);
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v___x_960_);
v___y_949_ = v___x_961_;
goto v___jp_948_;
}
else
{
lean_object* v___x_963_; 
lean_dec(v_val_955_);
lean_dec(v_key_954_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v_x_934_);
lean_ctor_set(v___x_957_, 0, v_x_933_);
v___x_963_ = v___x_957_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_x_933_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v_x_934_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
v___y_949_ = v___x_963_;
goto v___jp_948_;
}
}
}
}
case 1:
{
lean_object* v_node_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_978_; 
v_node_966_ = lean_ctor_get(v_v_945_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v_v_945_);
if (v_isSharedCheck_978_ == 0)
{
v___x_968_ = v_v_945_;
v_isShared_969_ = v_isSharedCheck_978_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_node_966_);
lean_dec(v_v_945_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_978_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
size_t v___x_970_; size_t v___x_971_; size_t v___x_972_; size_t v___x_973_; lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_970_ = ((size_t)5ULL);
v___x_971_ = lean_usize_shift_right(v_x_931_, v___x_970_);
v___x_972_ = ((size_t)1ULL);
v___x_973_ = lean_usize_add(v_x_932_, v___x_972_);
v___x_974_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(v_node_966_, v___x_971_, v___x_973_, v_x_933_, v_x_934_);
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 0, v___x_974_);
v___x_976_ = v___x_968_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_974_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
v___y_949_ = v___x_976_;
goto v___jp_948_;
}
}
}
case 2:
{
lean_object* v___x_979_; 
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v_x_933_);
lean_ctor_set(v___x_979_, 1, v_x_934_);
v___y_949_ = v___x_979_;
goto v___jp_948_;
}
default: LEAN_UNREACHABLE();
}
v___jp_948_:
{
lean_object* v___x_950_; lean_object* v___x_952_; 
v___x_950_ = lean_array_fset(v_xs_x27_947_, v_j_938_, v___y_949_);
lean_dec(v_j_938_);
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 0, v___x_950_);
v___x_952_ = v___x_942_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_950_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
}
else
{
lean_object* v_ks_982_; lean_object* v_vs_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1001_; 
v_ks_982_ = lean_ctor_get(v_x_930_, 0);
v_vs_983_ = lean_ctor_get(v_x_930_, 1);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_x_930_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_985_ = v_x_930_;
v_isShared_986_ = v_isSharedCheck_1001_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_vs_983_);
lean_inc(v_ks_982_);
lean_dec(v_x_930_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1001_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_ks_982_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_vs_983_);
v___x_988_ = v_reuseFailAlloc_1000_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v_newNode_989_; size_t v___x_990_; uint8_t v___x_991_; 
v_newNode_989_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5___redArg(v___x_988_, v_x_933_, v_x_934_);
v___x_990_ = ((size_t)7ULL);
v___x_991_ = lean_usize_dec_le(v___x_990_, v_x_932_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_992_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_989_);
v___x_993_ = lean_unsigned_to_nat(4u);
v___x_994_ = lean_nat_dec_lt(v___x_992_, v___x_993_);
lean_dec(v___x_992_);
if (v___x_994_ == 0)
{
lean_object* v_ks_995_; lean_object* v_vs_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v_ks_995_ = lean_ctor_get(v_newNode_989_, 0);
lean_inc_ref(v_ks_995_);
v_vs_996_ = lean_ctor_get(v_newNode_989_, 1);
lean_inc_ref(v_vs_996_);
lean_dec_ref(v_newNode_989_);
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_999_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg(v_x_932_, v_ks_995_, v_vs_996_, v___x_997_, v___x_998_);
lean_dec_ref(v_vs_996_);
lean_dec_ref(v_ks_995_);
return v___x_999_;
}
else
{
return v_newNode_989_;
}
}
else
{
return v_newNode_989_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg(size_t v_depth_1002_, lean_object* v_keys_1003_, lean_object* v_vals_1004_, lean_object* v_i_1005_, lean_object* v_entries_1006_){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_array_get_size(v_keys_1003_);
v___x_1008_ = lean_nat_dec_lt(v_i_1005_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_dec(v_i_1005_);
return v_entries_1006_;
}
else
{
lean_object* v_k_1009_; lean_object* v_v_1010_; uint64_t v___x_1011_; size_t v_h_1012_; size_t v___x_1013_; lean_object* v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; size_t v_h_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v_k_1009_ = lean_array_fget_borrowed(v_keys_1003_, v_i_1005_);
v_v_1010_ = lean_array_fget_borrowed(v_vals_1004_, v_i_1005_);
v___x_1011_ = l_Lean_instHashableMVarId_hash(v_k_1009_);
v_h_1012_ = lean_uint64_to_usize(v___x_1011_);
v___x_1013_ = ((size_t)5ULL);
v___x_1014_ = lean_unsigned_to_nat(1u);
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_sub(v_depth_1002_, v___x_1015_);
v___x_1017_ = lean_usize_mul(v___x_1013_, v___x_1016_);
v_h_1018_ = lean_usize_shift_right(v_h_1012_, v___x_1017_);
v___x_1019_ = lean_nat_add(v_i_1005_, v___x_1014_);
lean_dec(v_i_1005_);
lean_inc(v_v_1010_);
lean_inc(v_k_1009_);
v___x_1020_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(v_entries_1006_, v_h_1018_, v_depth_1002_, v_k_1009_, v_v_1010_);
v_i_1005_ = v___x_1019_;
v_entries_1006_ = v___x_1020_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_depth_1022_, lean_object* v_keys_1023_, lean_object* v_vals_1024_, lean_object* v_i_1025_, lean_object* v_entries_1026_){
_start:
{
size_t v_depth_boxed_1027_; lean_object* v_res_1028_; 
v_depth_boxed_1027_ = lean_unbox_usize(v_depth_1022_);
lean_dec(v_depth_1022_);
v_res_1028_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg(v_depth_boxed_1027_, v_keys_1023_, v_vals_1024_, v_i_1025_, v_entries_1026_);
lean_dec_ref(v_vals_1024_);
lean_dec_ref(v_keys_1023_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_1029_, lean_object* v_x_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_, lean_object* v_x_1033_){
_start:
{
size_t v_x_2382__boxed_1034_; size_t v_x_2383__boxed_1035_; lean_object* v_res_1036_; 
v_x_2382__boxed_1034_ = lean_unbox_usize(v_x_1030_);
lean_dec(v_x_1030_);
v_x_2383__boxed_1035_ = lean_unbox_usize(v_x_1031_);
lean_dec(v_x_1031_);
v_res_1036_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(v_x_1029_, v_x_2382__boxed_1034_, v_x_2383__boxed_1035_, v_x_1032_, v_x_1033_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1___redArg(lean_object* v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_){
_start:
{
uint64_t v___x_1040_; size_t v___x_1041_; size_t v___x_1042_; lean_object* v___x_1043_; 
v___x_1040_ = l_Lean_instHashableMVarId_hash(v_x_1038_);
v___x_1041_ = lean_uint64_to_usize(v___x_1040_);
v___x_1042_ = ((size_t)1ULL);
v___x_1043_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(v_x_1037_, v___x_1041_, v___x_1042_, v_x_1038_, v_x_1039_);
return v___x_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(lean_object* v_mvarId_1044_, lean_object* v_val_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___x_1048_; lean_object* v_mctx_1049_; lean_object* v_cache_1050_; lean_object* v_zetaDeltaFVarIds_1051_; lean_object* v_postponed_1052_; lean_object* v_diag_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1082_; 
v___x_1048_ = lean_st_ref_take(v___y_1046_);
v_mctx_1049_ = lean_ctor_get(v___x_1048_, 0);
v_cache_1050_ = lean_ctor_get(v___x_1048_, 1);
v_zetaDeltaFVarIds_1051_ = lean_ctor_get(v___x_1048_, 2);
v_postponed_1052_ = lean_ctor_get(v___x_1048_, 3);
v_diag_1053_ = lean_ctor_get(v___x_1048_, 4);
v_isSharedCheck_1082_ = !lean_is_exclusive(v___x_1048_);
if (v_isSharedCheck_1082_ == 0)
{
v___x_1055_ = v___x_1048_;
v_isShared_1056_ = v_isSharedCheck_1082_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_diag_1053_);
lean_inc(v_postponed_1052_);
lean_inc(v_zetaDeltaFVarIds_1051_);
lean_inc(v_cache_1050_);
lean_inc(v_mctx_1049_);
lean_dec(v___x_1048_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1082_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v_depth_1057_; lean_object* v_levelAssignDepth_1058_; lean_object* v_lmvarCounter_1059_; lean_object* v_mvarCounter_1060_; lean_object* v_lDecls_1061_; lean_object* v_decls_1062_; lean_object* v_userNames_1063_; lean_object* v_lAssignment_1064_; lean_object* v_eAssignment_1065_; lean_object* v_dAssignment_1066_; lean_object* v_instanceTypedMVars_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1081_; 
v_depth_1057_ = lean_ctor_get(v_mctx_1049_, 0);
v_levelAssignDepth_1058_ = lean_ctor_get(v_mctx_1049_, 1);
v_lmvarCounter_1059_ = lean_ctor_get(v_mctx_1049_, 2);
v_mvarCounter_1060_ = lean_ctor_get(v_mctx_1049_, 3);
v_lDecls_1061_ = lean_ctor_get(v_mctx_1049_, 4);
v_decls_1062_ = lean_ctor_get(v_mctx_1049_, 5);
v_userNames_1063_ = lean_ctor_get(v_mctx_1049_, 6);
v_lAssignment_1064_ = lean_ctor_get(v_mctx_1049_, 7);
v_eAssignment_1065_ = lean_ctor_get(v_mctx_1049_, 8);
v_dAssignment_1066_ = lean_ctor_get(v_mctx_1049_, 9);
v_instanceTypedMVars_1067_ = lean_ctor_get(v_mctx_1049_, 10);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_mctx_1049_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1069_ = v_mctx_1049_;
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_instanceTypedMVars_1067_);
lean_inc(v_dAssignment_1066_);
lean_inc(v_eAssignment_1065_);
lean_inc(v_lAssignment_1064_);
lean_inc(v_userNames_1063_);
lean_inc(v_decls_1062_);
lean_inc(v_lDecls_1061_);
lean_inc(v_mvarCounter_1060_);
lean_inc(v_lmvarCounter_1059_);
lean_inc(v_levelAssignDepth_1058_);
lean_inc(v_depth_1057_);
lean_dec(v_mctx_1049_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1074_; 
v___x_1071_ = lean_box(0);
v___x_1072_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1___redArg(v_eAssignment_1065_, v_mvarId_1044_, v_val_1045_);
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 8, v___x_1072_);
v___x_1074_ = v___x_1069_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_depth_1057_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v_levelAssignDepth_1058_);
lean_ctor_set(v_reuseFailAlloc_1080_, 2, v_lmvarCounter_1059_);
lean_ctor_set(v_reuseFailAlloc_1080_, 3, v_mvarCounter_1060_);
lean_ctor_set(v_reuseFailAlloc_1080_, 4, v_lDecls_1061_);
lean_ctor_set(v_reuseFailAlloc_1080_, 5, v_decls_1062_);
lean_ctor_set(v_reuseFailAlloc_1080_, 6, v_userNames_1063_);
lean_ctor_set(v_reuseFailAlloc_1080_, 7, v_lAssignment_1064_);
lean_ctor_set(v_reuseFailAlloc_1080_, 8, v___x_1072_);
lean_ctor_set(v_reuseFailAlloc_1080_, 9, v_dAssignment_1066_);
lean_ctor_set(v_reuseFailAlloc_1080_, 10, v_instanceTypedMVars_1067_);
v___x_1074_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
lean_object* v___x_1076_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 0, v___x_1074_);
v___x_1076_ = v___x_1055_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1074_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_cache_1050_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_zetaDeltaFVarIds_1051_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v_postponed_1052_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_diag_1053_);
v___x_1076_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; uint8_t v_tag_1078_; 
v___x_1077_ = lean_st_ref_put(v___y_1046_, v___x_1076_);
v_tag_1078_ = 0;
struct lean_results_1 _res = {v___x_1071_, v_tag_1078_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg___boxed(lean_object* v_mvarId_1083_, lean_object* v_val_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_1083_, v_val_1084_, v___y_1085_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
lean_dec(v___y_1085_);
return v_res_1087_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__0));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congr___lam__0(lean_object* v_mvarId_1092_, uint8_t v_addImplicitArgs_1093_, uint8_t v_nameSubgoals_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v___y_1100_; uint8_t v___y_1101_; 
lean_inc(v_mvarId_1092_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1092_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_object* v___y_1102_; uint8_t v___y_1103_; 
lean_inc(v_mvarId_1092_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhsRhsCore(v_mvarId_1092_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
lean_object* v_fst_1104_; lean_object* v_snd_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1150_; 
v_fst_1104_ = lean_ctor_get(v___y_1102_, 0);
v_snd_1105_ = lean_ctor_get(v___y_1102_, 1);
v_isSharedCheck_1150_ = !lean_is_exclusive(v___y_1102_);
if (v_isSharedCheck_1150_ == 0)
{
v___x_1107_ = v___y_1102_;
v_isShared_1108_ = v_isSharedCheck_1150_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_snd_1105_);
lean_inc(v_fst_1104_);
lean_dec(v___y_1102_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1150_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___y_1109_; uint8_t v___y_1110_; lean_object* v___x_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_fst_1104_, v___y_1096_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
v___x_1111_ = l_Lean_Expr_cleanupAnnotations(v___y_1109_);
lean_dec(v___y_1109_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_isImplies(v___x_1111_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_unbox(v___y_1112_);
lean_dec(v___y_1112_);
if (v___x_1114_ == 0)
{
uint8_t v___x_1115_; 
v___x_1115_ = l_Lean_Expr_isApp(v___x_1111_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_dec(v_snd_1105_);
lean_dec(v___y_1100_);
lean_dec(v_mvarId_1092_);
v___x_1116_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1, &l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__1);
v___x_1117_ = l_Lean_indentExpr(v___x_1111_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set_tag(v___x_1107_, 8);
lean_ctor_set(v___x_1107_, 1, v___x_1117_);
lean_ctor_set(v___x_1107_, 0, v___x_1116_);
v___x_1119_ = v___x_1107_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1122_, 1, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_1119_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
}
}
else
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___y_1126_; uint8_t v___y_1127_; 
lean_del_object(v___x_1107_);
v___x_1123_ = l_Lean_Expr_getAppFn(v___x_1111_);
v___x_1124_ = l_Lean_Expr_getAppNumArgs(v___x_1111_);
v___x_1125_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1124_, v___x_1111_);
lean_dec_ref(v___x_1111_);
lean_dec(v___x_1124_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm(v___y_1100_, v___x_1123_, v___x_1125_, v_addImplicitArgs_1093_, v_nameSubgoals_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
lean_object* v_snd_1128_; lean_object* v_fst_1129_; lean_object* v_fst_1130_; lean_object* v_snd_1131_; lean_object* v___x_1132_; lean_object* v___y_1133_; uint8_t v___y_1134_; 
v_snd_1128_ = lean_ctor_get(v___y_1126_, 1);
lean_inc(v_snd_1128_);
v_fst_1129_ = lean_ctor_get(v___y_1126_, 0);
lean_inc_n(v_fst_1129_, 2);
lean_dec(v___y_1126_);
v_fst_1130_ = lean_ctor_get(v_snd_1128_, 0);
lean_inc(v_fst_1130_);
v_snd_1131_ = lean_ctor_get(v_snd_1128_, 1);
lean_inc(v_snd_1131_);
lean_dec(v_snd_1128_);
v___x_1132_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congr___lam__0___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(v___x_1132_, v_snd_1105_, v_fst_1129_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v___y_1135_; uint8_t v___y_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v_tag_1140_; 
lean_dec(v___y_1133_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_1092_, v_fst_1129_, v___y_1096_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
lean_dec(v___y_1135_);
v___x_1137_ = lean_array_to_list(v_fst_1130_);
v___x_1138_ = lean_array_to_list(v_snd_1131_);
v___x_1139_ = l_List_appendTR___redArg(v___x_1137_, v___x_1138_);
v_tag_1140_ = 0;
struct lean_results_1 _res = {v___x_1139_, v_tag_1140_};
return _res;
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v_snd_1131_);
lean_dec(v_fst_1130_);
lean_dec(v_fst_1129_);
lean_dec(v_mvarId_1092_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1141_};
return _res;
}
}
else
{
uint8_t v_tag_1142_; 
lean_dec(v_snd_1105_);
lean_dec(v_mvarId_1092_);
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1126_, v_tag_1142_};
return _res;
}
}
}
else
{
lean_object* v___y_1143_; uint8_t v___y_1144_; 
lean_dec_ref(v___x_1111_);
lean_del_object(v___x_1107_);
lean_dec(v_snd_1105_);
lean_dec(v___y_1100_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies(v_mvarId_1092_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v___y_1143_ = _res.v0;
v___y_1144_ = _res.v1;
}
if (v___y_1144_ == 0)
{
lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v_tag_1147_; 
v___x_1145_ = lean_box(0);
v___x_1146_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Conv_congr_spec__2(v___y_1143_, v___x_1145_);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v___x_1146_, v_tag_1147_};
return _res;
}
else
{
uint8_t v_tag_1148_; 
v_tag_1148_ = 1;
struct lean_results_1 _res = {v___y_1143_, v_tag_1148_};
return _res;
}
}
}
else
{
uint8_t v_tag_1149_; 
lean_dec_ref(v___x_1111_);
lean_del_object(v___x_1107_);
lean_dec(v_snd_1105_);
lean_dec(v___y_1100_);
lean_dec(v_mvarId_1092_);
v_tag_1149_ = 1;
struct lean_results_1 _res = {v___y_1112_, v_tag_1149_};
return _res;
}
}
}
else
{
uint8_t v_tag_1151_; 
lean_dec(v___y_1100_);
lean_dec(v_mvarId_1092_);
v_tag_1151_ = 1;
struct lean_results_1 _res = {v___y_1102_, v_tag_1151_};
return _res;
}
}
else
{
uint8_t v_tag_1152_; 
lean_dec(v_mvarId_1092_);
v_tag_1152_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congr___lam__0___boxed(lean_object* v_mvarId_1153_, lean_object* v_addImplicitArgs_1154_, lean_object* v_nameSubgoals_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
uint8_t v_addImplicitArgs_boxed_1161_; uint8_t v_nameSubgoals_boxed_1162_; lean_object* v_res_1163_; 
v_addImplicitArgs_boxed_1161_ = lean_unbox(v_addImplicitArgs_1154_);
v_nameSubgoals_boxed_1162_ = lean_unbox(v_nameSubgoals_1155_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congr___lam__0(v_mvarId_1153_, v_addImplicitArgs_boxed_1161_, v_nameSubgoals_boxed_1162_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
v_res_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1163_, 0, _res.v0);
}
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
return v_res_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congr(lean_object* v_mvarId_1164_, uint8_t v_addImplicitArgs_1165_, uint8_t v_nameSubgoals_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___f_1174_; 
v___x_1172_ = lean_box(v_addImplicitArgs_1165_);
v___x_1173_ = lean_box(v_nameSubgoals_1166_);
lean_inc(v_mvarId_1164_);
v___f_1174_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_congr___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1174_, 0, v_mvarId_1164_);
lean_closure_set(v___f_1174_, 1, v___x_1172_);
lean_closure_set(v___f_1174_, 2, v___x_1173_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_1164_, v___f_1174_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congr___boxed(lean_object* v_mvarId_1177_, lean_object* v_addImplicitArgs_1178_, lean_object* v_nameSubgoals_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
uint8_t v_addImplicitArgs_boxed_1185_; uint8_t v_nameSubgoals_boxed_1186_; lean_object* v_res_1187_; 
v_addImplicitArgs_boxed_1185_ = lean_unbox(v_addImplicitArgs_1178_);
v_nameSubgoals_boxed_1186_ = lean_unbox(v_nameSubgoals_1179_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congr(v_mvarId_1177_, v_addImplicitArgs_boxed_1185_, v_nameSubgoals_boxed_1186_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_);
v_res_1187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1187_, 0, _res.v0);
}
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
lean_dec(v_a_1181_);
lean_dec_ref(v_a_1180_);
return v_res_1187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1(lean_object* v_mvarId_1188_, lean_object* v_val_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_1188_, v_val_1189_, v___y_1191_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___boxed(lean_object* v_mvarId_1197_, lean_object* v_val_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v_res_1204_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1(v_mvarId_1197_, v_val_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
v_res_1204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1204_, 0, _res.v0);
}
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1(lean_object* v_00_u03b2_1205_, lean_object* v_x_1206_, lean_object* v_x_1207_, lean_object* v_x_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1___redArg(v_x_1206_, v_x_1207_, v_x_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_1210_, lean_object* v_x_1211_, size_t v_x_1212_, size_t v_x_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___redArg(v_x_1211_, v_x_1212_, v_x_1213_, v_x_1214_, v_x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_, lean_object* v_x_1220_, lean_object* v_x_1221_, lean_object* v_x_1222_){
_start:
{
size_t v_x_2798__boxed_1223_; size_t v_x_2799__boxed_1224_; lean_object* v_res_1225_; 
v_x_2798__boxed_1223_ = lean_unbox_usize(v_x_1219_);
lean_dec(v_x_1219_);
v_x_2799__boxed_1224_ = lean_unbox_usize(v_x_1220_);
lean_dec(v_x_1220_);
v_res_1225_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3(v_00_u03b2_1217_, v_x_1218_, v_x_2798__boxed_1223_, v_x_2799__boxed_1224_, v_x_1221_, v_x_1222_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_1226_, lean_object* v_n_1227_, lean_object* v_k_1228_, lean_object* v_v_1229_){
_start:
{
lean_object* v___x_1230_; 
v___x_1230_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5___redArg(v_n_1227_, v_k_1228_, v_v_1229_);
return v___x_1230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1231_, size_t v_depth_1232_, lean_object* v_keys_1233_, lean_object* v_vals_1234_, lean_object* v_heq_1235_, lean_object* v_i_1236_, lean_object* v_entries_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___redArg(v_depth_1232_, v_keys_1233_, v_vals_1234_, v_i_1236_, v_entries_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1239_, lean_object* v_depth_1240_, lean_object* v_keys_1241_, lean_object* v_vals_1242_, lean_object* v_heq_1243_, lean_object* v_i_1244_, lean_object* v_entries_1245_){
_start:
{
size_t v_depth_boxed_1246_; lean_object* v_res_1247_; 
v_depth_boxed_1246_ = lean_unbox_usize(v_depth_1240_);
lean_dec(v_depth_1240_);
v_res_1247_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__6(v_00_u03b2_1239_, v_depth_boxed_1246_, v_keys_1241_, v_vals_1242_, v_heq_1243_, v_i_1244_, v_entries_1245_);
lean_dec_ref(v_vals_1242_);
lean_dec_ref(v_keys_1241_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_1248_, lean_object* v_x_1249_, lean_object* v_x_1250_, lean_object* v_x_1251_, lean_object* v_x_1252_){
_start:
{
lean_object* v___x_1253_; 
v___x_1253_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1_spec__3_spec__5_spec__6___redArg(v_x_1249_, v_x_1250_, v_x_1251_, v_x_1252_);
return v___x_1253_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_Tactic_Conv_evalCongr_spec__0(lean_object* v_a_1254_, lean_object* v_a_1255_){
_start:
{
if (!lean_is_scalar(v_a_1254_))
{
lean_object* v_head_1257_; 
v_head_1257_ = lean_ctor_get(v_a_1254_, 0);
if (!lean_is_scalar(v_head_1257_))
{
lean_object* v_tail_1260_; lean_object* v_val_1261_; lean_object* v___x_1262_; 
lean_inc_ref(v_head_1257_);
v_tail_1260_ = lean_ctor_get(v_a_1254_, 1);
lean_inc(v_tail_1260_);
lean_dec_ref_known(v_a_1254_, 2);
v_val_1261_ = lean_ctor_get(v_head_1257_, 0);
lean_inc(v_val_1261_);
lean_dec_ref_known(v_head_1257_, 1);
v___x_1262_ = lean_array_push(v_a_1255_, v_val_1261_);
v_a_1254_ = v_tail_1260_;
v_a_1255_ = v___x_1262_;
goto _start;
}
else
{
lean_object* v_tail_1258_; 
v_tail_1258_ = lean_ctor_get(v_a_1254_, 1);
lean_inc(v_tail_1258_);
lean_dec_ref_known(v_a_1254_, 2);
v_a_1254_ = v_tail_1258_;
goto _start;
}
}
else
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_array_to_list(v_a_1255_);
return v___x_1256_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalCongr___redArg(lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v___y_1272_; uint8_t v___y_1273_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
if (v___y_1273_ == 0)
{
uint8_t v___x_1274_; uint8_t v___x_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v___x_1274_ = 0;
v___x_1275_ = 1;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congr(v___y_1272_, v___x_1274_, v___x_1275_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1278_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalCongr___redArg___closed__0));
v___x_1279_ = l_List_filterMapTR_go___at___00Lean_Elab_Tactic_Conv_evalCongr_spec__0(v___y_1276_, v___x_1278_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1279_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
}
else
{
uint8_t v_tag_1282_; 
v_tag_1282_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1282_};
return _res;
}
}
else
{
uint8_t v_tag_1283_; 
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1272_, v_tag_1283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalCongr___redArg___boxed(lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v_res_1290_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalCongr___redArg(v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
v_res_1290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1290_, 0, _res.v0);
}
lean_dec(v_a_1288_);
lean_dec_ref(v_a_1287_);
lean_dec(v_a_1286_);
lean_dec_ref(v_a_1285_);
lean_dec(v_a_1284_);
return v_res_1290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalCongr(lean_object* v_x_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalCongr___redArg(v_a_1293_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalCongr___boxed(lean_object* v_x_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_res_1313_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalCongr(v_x_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_);
v_res_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1313_, 0, _res.v0);
}
lean_dec(v_a_1311_);
lean_dec_ref(v_a_1310_);
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec_ref(v_a_1306_);
lean_dec(v_a_1305_);
lean_dec_ref(v_a_1304_);
lean_dec(v_x_1303_);
return v_res_1313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1(){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1328_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1329_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__0));
v___x_1330_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2));
v___x_1331_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalCongr___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1328_, v___x_1329_, v___x_1330_, v___x_1331_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___boxed(lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1();
v_res_1335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1335_, 0, _res.v0);
}
return v_res_1335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3(){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___closed__2));
v___x_1363_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1362_, v___x_1363_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___boxed(lean_object* v_a_1366_){
_start:
{
lean_object* v_res_1367_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3();
v_res_1367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1367_, 0, _res.v0);
}
return v_res_1367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0(lean_object* v_as_1368_, size_t v_i_1369_, size_t v_stop_1370_, lean_object* v_b_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
uint8_t v___x_1377_; 
v___x_1377_ = lean_usize_dec_eq(v_i_1369_, v_stop_1370_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v___y_1379_; uint8_t v___y_1380_; 
v___x_1378_ = lean_array_uget_borrowed(v_as_1368_, v_i_1369_);
lean_inc(v___x_1378_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_b_1371_, v___x_1378_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v___y_1379_ = _res.v0;
v___y_1380_ = _res.v1;
}
if (v___y_1380_ == 0)
{
size_t v___x_1381_; size_t v___x_1382_; 
v___x_1381_ = ((size_t)1ULL);
v___x_1382_ = lean_usize_add(v_i_1369_, v___x_1381_);
v_i_1369_ = v___x_1382_;
v_b_1371_ = v___y_1379_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1379_, v___y_1380_};
return _res;
}
}
else
{
uint8_t v_tag_1385_; 
v_tag_1385_ = 0;
struct lean_results_1 _res = {v_b_1371_, v_tag_1385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0___boxed(lean_object* v_as_1386_, lean_object* v_i_1387_, lean_object* v_stop_1388_, lean_object* v_b_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
size_t v_i_boxed_1395_; size_t v_stop_boxed_1396_; lean_object* v_res_1397_; 
v_i_boxed_1395_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_stop_boxed_1396_ = lean_unbox_usize(v_stop_1388_);
lean_dec(v_stop_1388_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0(v_as_1386_, v_i_boxed_1395_, v_stop_boxed_1396_, v_b_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec_ref(v_as_1386_);
return v_res_1397_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__2));
v___x_1403_ = l_Lean_stringToMessageData(v___x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrFunN___lam__0(lean_object* v_mvarId_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___y_1410_; uint8_t v___y_1411_; 
lean_inc(v_mvarId_1404_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhsRhsCore(v_mvarId_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
if (v___y_1411_ == 0)
{
lean_object* v_fst_1412_; lean_object* v_snd_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1478_; 
v_fst_1412_ = lean_ctor_get(v___y_1410_, 0);
v_snd_1413_ = lean_ctor_get(v___y_1410_, 1);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___y_1410_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1415_ = v___y_1410_;
v_isShared_1416_ = v_isSharedCheck_1478_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_snd_1413_);
lean_inc(v_fst_1412_);
lean_dec(v___y_1410_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1478_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v_a_1425_; lean_object* v_f_1436_; lean_object* v_xs_1437_; lean_object* v___y_1438_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1456_; uint8_t v___y_1457_; lean_object* v___x_1458_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1463_; uint8_t v___x_1469_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_fst_1412_, v___y_1406_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
v___x_1458_ = l_Lean_Expr_cleanupAnnotations(v___y_1456_);
lean_dec(v___y_1456_);
v___x_1469_ = l_Lean_Expr_isApp(v___x_1458_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1473_; 
lean_dec(v_snd_1413_);
lean_dec(v_mvarId_1404_);
v___x_1470_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3, &l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__3);
v___x_1471_ = l_Lean_indentExpr(v___x_1458_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set_tag(v___x_1415_, 8);
lean_ctor_set(v___x_1415_, 1, v___x_1471_);
lean_ctor_set(v___x_1415_, 0, v___x_1470_);
v___x_1473_ = v___x_1415_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___y_1474_; uint8_t v___y_1475_; uint8_t v_tag_1476_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_1473_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
v_tag_1476_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1476_};
return _res;
}
}
else
{
lean_del_object(v___x_1415_);
v___y_1460_ = v___y_1405_;
v___y_1461_ = v___y_1406_;
v___y_1462_ = v___y_1407_;
v___y_1463_ = v___y_1408_;
goto v___jp_1459_;
}
v___jp_1417_:
{
lean_object* v___y_1426_; uint8_t v___y_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_1404_, v_a_1425_, v___y_1424_);
v___y_1426_ = _res.v0;
v___y_1427_ = _res.v1;
}
lean_dec(v___y_1426_);
v___x_1428_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__0));
v___x_1429_ = l_Lean_mkAppN(v___y_1420_, v___y_1423_);
lean_dec_ref(v___y_1423_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v___x_1428_, v_snd_1413_, v___x_1429_, v___y_1419_, v___y_1424_, v___y_1418_, v___y_1422_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
lean_object* v___x_1432_; uint8_t v_tag_1433_; 
lean_dec(v___y_1430_);
v___x_1432_ = l_Lean_Expr_mvarId_x21(v___y_1421_);
lean_dec_ref(v___y_1421_);
v_tag_1433_ = 0;
struct lean_results_1 _res = {v___x_1432_, v_tag_1433_};
return _res;
}
else
{
uint8_t v_tag_1434_; 
lean_dec_ref(v___y_1421_);
v_tag_1434_ = 1;
struct lean_results_1 _res = {v___y_1430_, v_tag_1434_};
return _res;
}
}
v___jp_1435_:
{
lean_object* v___x_1442_; lean_object* v___y_1443_; uint8_t v___y_1444_; 
v___x_1442_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v_f_1436_, v___x_1442_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
v___y_1443_ = _res.v0;
v___y_1444_ = _res.v1;
}
if (v___y_1444_ == 0)
{
lean_object* v_fst_1445_; lean_object* v_snd_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v_fst_1445_ = lean_ctor_get(v___y_1443_, 0);
lean_inc(v_fst_1445_);
v_snd_1446_ = lean_ctor_get(v___y_1443_, 1);
lean_inc(v_snd_1446_);
lean_dec(v___y_1443_);
v___x_1447_ = lean_unsigned_to_nat(0u);
v___x_1448_ = lean_array_get_size(v_xs_1437_);
v___x_1449_ = lean_nat_dec_lt(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_inc(v_snd_1446_);
v___y_1418_ = v___y_1440_;
v___y_1419_ = v___y_1438_;
v___y_1420_ = v_fst_1445_;
v___y_1421_ = v_snd_1446_;
v___y_1422_ = v___y_1441_;
v___y_1423_ = v_xs_1437_;
v___y_1424_ = v___y_1439_;
v_a_1425_ = v_snd_1446_;
goto v___jp_1417_;
}
else
{
size_t v___x_1450_; size_t v___x_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; 
v___x_1450_ = ((size_t)0ULL);
v___x_1451_ = lean_usize_of_nat(v___x_1448_);
lean_inc(v_snd_1446_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Conv_congrFunN_spec__0(v_xs_1437_, v___x_1450_, v___x_1451_, v_snd_1446_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
v___y_1418_ = v___y_1440_;
v___y_1419_ = v___y_1438_;
v___y_1420_ = v_fst_1445_;
v___y_1421_ = v_snd_1446_;
v___y_1422_ = v___y_1441_;
v___y_1423_ = v_xs_1437_;
v___y_1424_ = v___y_1439_;
v_a_1425_ = v___y_1452_;
goto v___jp_1417_;
}
else
{
uint8_t v_tag_1454_; 
lean_dec(v_snd_1446_);
lean_dec(v_fst_1445_);
lean_dec_ref(v_xs_1437_);
lean_dec(v_snd_1413_);
lean_dec(v_mvarId_1404_);
v_tag_1454_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1454_};
return _res;
}
}
}
else
{
uint8_t v_tag_1455_; 
lean_dec_ref(v_xs_1437_);
lean_dec(v_snd_1413_);
lean_dec(v_mvarId_1404_);
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1443_, v_tag_1455_};
return _res;
}
}
v___jp_1459_:
{
lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1464_ = l_Lean_Expr_getAppFn(v___x_1458_);
v___x_1465_ = l_Lean_Expr_isApp(v___x_1458_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1466_; 
lean_dec_ref(v___x_1458_);
v___x_1466_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___closed__1));
v_f_1436_ = v___x_1464_;
v_xs_1437_ = v___x_1466_;
v___y_1438_ = v___y_1460_;
v___y_1439_ = v___y_1461_;
v___y_1440_ = v___y_1462_;
v___y_1441_ = v___y_1463_;
goto v___jp_1435_;
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1467_ = l_Lean_Expr_getAppNumArgs(v___x_1458_);
v___x_1468_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1467_, v___x_1458_);
lean_dec_ref(v___x_1458_);
lean_dec(v___x_1467_);
v_f_1436_ = v___x_1464_;
v_xs_1437_ = v___x_1468_;
v___y_1438_ = v___y_1460_;
v___y_1439_ = v___y_1461_;
v___y_1440_ = v___y_1462_;
v___y_1441_ = v___y_1463_;
goto v___jp_1435_;
}
}
}
}
else
{
uint8_t v_tag_1479_; 
lean_dec(v_mvarId_1404_);
v_tag_1479_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___boxed(lean_object* v_mvarId_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrFunN___lam__0(v_mvarId_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrFunN(lean_object* v_mvarId_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v___f_1493_; 
lean_inc(v_mvarId_1487_);
v___f_1493_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_congrFunN___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1493_, 0, v_mvarId_1487_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_1487_, v___f_1493_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrFunN___boxed(lean_object* v_mvarId_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrFunN(v_mvarId_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
lean_dec(v_a_1500_);
lean_dec_ref(v_a_1499_);
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__0(lean_object* v_msg_1503_){
_start:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1504_ = lean_box(0);
v___x_1505_ = lean_panic_fn_borrowed(v___x_1504_, v_msg_1503_);
return v___x_1505_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1507_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2));
v___x_1508_ = lean_unsigned_to_nat(30u);
v___x_1509_ = lean_unsigned_to_nat(150u);
v___x_1510_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__0));
v___x_1511_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0));
v___x_1512_ = l_mkPanicMessageWithDecl(v___x_1511_, v___x_1510_, v___x_1509_, v___x_1508_, v___x_1507_);
return v___x_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0(lean_object* v_fst_1513_, lean_object* v_snd_1514_, lean_object* v_fst_1515_, lean_object* v_fst_1516_, lean_object* v_00___1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v___x_1523_; lean_object* v___y_1524_; uint8_t v___y_1525_; 
v___x_1523_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1(v___x_1523_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1524_ = _res.v0;
v___y_1525_ = _res.v1;
}
if (v___y_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v_tag_1530_; 
lean_dec(v___y_1524_);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v_fst_1513_);
lean_ctor_set(v___x_1526_, 1, v_snd_1514_);
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v_fst_1515_);
lean_ctor_set(v___x_1527_, 1, v___x_1526_);
v___x_1528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1528_, 0, v_fst_1516_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v___x_1529_, v_tag_1530_};
return _res;
}
else
{
uint8_t v_tag_1531_; 
lean_dec(v_fst_1516_);
lean_dec(v_fst_1515_);
lean_dec(v_snd_1514_);
lean_dec(v_fst_1513_);
v_tag_1531_ = 1;
struct lean_results_1 _res = {v___y_1524_, v_tag_1531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0___boxed(lean_object* v_fst_1532_, lean_object* v_snd_1533_, lean_object* v_fst_1534_, lean_object* v_fst_1535_, lean_object* v_00___1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v_res_1542_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0(v_fst_1532_, v_snd_1533_, v_fst_1534_, v_fst_1535_, v_00___1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
v_res_1542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1542_, 0, _res.v0);
}
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
return v_res_1542_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1(lean_object* v_snd_1543_, lean_object* v_snd_1544_, lean_object* v___x_1545_, lean_object* v___x_1546_, lean_object* v_____r_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v_tag_1559_; 
v___x_1553_ = l_Lean_Expr_mvarId_x21(v_snd_1543_);
v___x_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1553_);
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
lean_ctor_set(v___x_1555_, 1, v_snd_1544_);
v___x_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1545_);
lean_ctor_set(v___x_1556_, 1, v___x_1555_);
v___x_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1557_, 0, v___x_1546_);
lean_ctor_set(v___x_1557_, 1, v___x_1556_);
v___x_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1___boxed(lean_object* v_snd_1560_, lean_object* v_snd_1561_, lean_object* v___x_1562_, lean_object* v___x_1563_, lean_object* v_____r_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1(v_snd_1560_, v_snd_1561_, v___x_1562_, v___x_1563_, v_____r_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec_ref(v_snd_1560_);
return v_res_1570_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__0));
v___x_1573_ = l_Lean_stringToMessageData(v___x_1572_);
return v___x_1573_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg(lean_object* v_upperBound_1574_, lean_object* v_args_1575_, lean_object* v___x_1576_, lean_object* v_origTag_1577_, lean_object* v_tacticName_1578_, lean_object* v_a_1579_, lean_object* v_b_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
lean_object* v_a_1587_; lean_object* v___y_1593_; uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_lt(v_a_1579_, v_upperBound_1574_);
if (v___x_1600_ == 0)
{
uint8_t v_tag_1601_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_tag_1601_ = 0;
struct lean_results_1 _res = {v_b_1580_, v_tag_1601_};
return _res;
}
else
{
lean_object* v_snd_1602_; lean_object* v_snd_1603_; lean_object* v_fst_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1698_; 
v_snd_1602_ = lean_ctor_get(v_b_1580_, 1);
lean_inc(v_snd_1602_);
v_snd_1603_ = lean_ctor_get(v_snd_1602_, 1);
lean_inc(v_snd_1603_);
v_fst_1604_ = lean_ctor_get(v_b_1580_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_b_1580_);
if (v_isSharedCheck_1698_ == 0)
{
lean_object* v_unused_1699_; 
v_unused_1699_ = lean_ctor_get(v_b_1580_, 1);
lean_dec(v_unused_1699_);
v___x_1606_ = v_b_1580_;
v_isShared_1607_ = v_isSharedCheck_1698_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_fst_1604_);
lean_dec(v_b_1580_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1698_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v_fst_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1696_; 
v_fst_1608_ = lean_ctor_get(v_snd_1602_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_snd_1602_);
if (v_isSharedCheck_1696_ == 0)
{
lean_object* v_unused_1697_; 
v_unused_1697_ = lean_ctor_get(v_snd_1602_, 1);
lean_dec(v_unused_1697_);
v___x_1610_ = v_snd_1602_;
v_isShared_1611_ = v_isSharedCheck_1696_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_fst_1608_);
lean_dec(v_snd_1602_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1696_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v_fst_1612_; lean_object* v_snd_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1695_; 
v_fst_1612_ = lean_ctor_get(v_snd_1603_, 0);
v_snd_1613_ = lean_ctor_get(v_snd_1603_, 1);
v_isSharedCheck_1695_ = !lean_is_exclusive(v_snd_1603_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1615_ = v_snd_1603_;
v_isShared_1616_ = v_isSharedCheck_1695_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_snd_1613_);
lean_inc(v_fst_1612_);
lean_dec(v_snd_1603_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1695_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1617_ = l_Lean_instInhabitedExpr;
v___x_1618_ = lean_array_get_borrowed(v___x_1617_, v_args_1575_, v_a_1579_);
v___x_1619_ = lean_array_fget_borrowed(v___x_1576_, v_a_1579_);
v___x_1620_ = lean_unbox(v___x_1619_);
switch(v___x_1620_)
{
case 1:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; 
lean_del_object(v___x_1615_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
v___x_1621_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0(v_fst_1612_, v_snd_1613_, v_fst_1608_, v_fst_1604_, v___x_1621_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___x_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1622_, 0, _res.v0);
}
v___y_1593_ = v___x_1622_;
goto v___jp_1592_;
}
case 2:
{
lean_object* v___y_1623_; uint8_t v___y_1624_; 
lean_del_object(v___x_1615_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
lean_inc(v_origTag_1577_);
lean_inc(v___x_1618_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v___x_1618_, v_origTag_1577_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___y_1623_ = _res.v0;
v___y_1624_ = _res.v1;
}
if (v___y_1624_ == 0)
{
lean_object* v_fst_1625_; lean_object* v_snd_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1645_; 
v_fst_1625_ = lean_ctor_get(v___y_1623_, 0);
v_snd_1626_ = lean_ctor_get(v___y_1623_, 1);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___y_1623_);
if (v_isSharedCheck_1645_ == 0)
{
v___x_1628_ = v___y_1623_;
v_isShared_1629_ = v_isSharedCheck_1645_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_snd_1626_);
lean_inc(v_fst_1625_);
lean_dec(v___y_1623_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1645_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_inc(v_fst_1625_);
v___x_1630_ = l_Lean_Expr_app___override(v_fst_1604_, v_fst_1625_);
lean_inc(v_snd_1626_);
lean_inc(v___x_1618_);
v___x_1631_ = l_Lean_mkApp3(v_fst_1608_, v___x_1618_, v_fst_1625_, v_snd_1626_);
if (!lean_is_scalar(v_fst_1612_))
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1637_; 
lean_dec_ref_known(v_fst_1612_, 1);
v___x_1634_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3);
lean_inc_ref(v_tacticName_1578_);
v___x_1635_ = l_Lean_stringToMessageData(v_tacticName_1578_);
if (v_isShared_1629_ == 0)
{
lean_ctor_set_tag(v___x_1628_, 8);
lean_ctor_set(v___x_1628_, 1, v___x_1635_);
lean_ctor_set(v___x_1628_, 0, v___x_1634_);
v___x_1637_ = v___x_1628_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v___x_1635_);
v___x_1637_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___y_1640_; uint8_t v___y_1641_; 
v___x_1638_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1);
v___x_1639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1637_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_1639_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
if (v___y_1641_ == 0)
{
lean_object* v___x_1642_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1(v_snd_1626_, v_snd_1613_, v___x_1631_, v___x_1630_, v___y_1640_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___x_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1642_, 0, _res.v0);
}
lean_dec(v_snd_1626_);
v___y_1593_ = v___x_1642_;
goto v___jp_1592_;
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref(v___x_1631_);
lean_dec_ref(v___x_1630_);
lean_dec(v_snd_1626_);
lean_dec(v_snd_1613_);
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1640_, v_tag_1643_};
return _res;
}
}
}
else
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
lean_del_object(v___x_1628_);
v___x_1632_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__1(v_snd_1626_, v_snd_1613_, v___x_1631_, v___x_1630_, v___x_1632_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___x_1633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1633_, 0, _res.v0);
}
lean_dec(v_snd_1626_);
v___y_1593_ = v___x_1633_;
goto v___jp_1592_;
}
}
}
else
{
uint8_t v_tag_1646_; 
lean_dec(v_snd_1613_);
lean_dec(v_fst_1612_);
lean_dec(v_fst_1608_);
lean_dec(v_fst_1604_);
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_tag_1646_ = 1;
struct lean_results_1 _res = {v___y_1623_, v_tag_1646_};
return _res;
}
}
case 4:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
lean_del_object(v___x_1615_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
v___x_1647_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___lam__0(v_fst_1612_, v_snd_1613_, v_fst_1608_, v_fst_1604_, v___x_1647_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___x_1648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1648_, 0, _res.v0);
}
v___y_1593_ = v___x_1648_;
goto v___jp_1592_;
}
case 5:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
lean_inc(v___x_1618_);
v___x_1649_ = l_Lean_Expr_app___override(v_fst_1608_, v___x_1618_);
lean_inc_ref(v___x_1649_);
v___x_1650_ = lean_infer_type(v___x_1649_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
if (lean_ptr_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1652_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 1);
v___x_1652_ = lean_whnf(v_a_1651_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
if (lean_ptr_tag(v___x_1652_) == 0)
{
lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1679_; 
v_a_1653_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1679_ == 0)
{
v___x_1655_ = v___x_1652_;
v_isShared_1656_ = v_isSharedCheck_1679_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_dec(v___x_1652_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1679_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1657_ = l_Lean_Expr_bindingDomain_x21(v_a_1653_);
lean_dec(v_a_1653_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set_tag(v___x_1655_, 1);
lean_ctor_set(v___x_1655_, 0, v___x_1657_);
v___x_1659_ = v___x_1655_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
uint8_t v___x_1660_; lean_object* v___x_1661_; lean_object* v___y_1662_; uint8_t v___y_1663_; 
v___x_1660_ = 0;
v___x_1661_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1659_, v___x_1660_, v___x_1661_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___y_1662_ = _res.v0;
v___y_1663_ = _res.v1;
}
if (v___y_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1669_; 
lean_inc_n(v___y_1662_, 2);
v___x_1664_ = l_Lean_Expr_app___override(v_fst_1604_, v___y_1662_);
v___x_1665_ = l_Lean_Expr_app___override(v___x_1649_, v___y_1662_);
v___x_1666_ = l_Lean_Expr_mvarId_x21(v___y_1662_);
lean_dec(v___y_1662_);
v___x_1667_ = lean_array_push(v_snd_1613_, v___x_1666_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 1, v___x_1667_);
v___x_1669_ = v___x_1615_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_fst_1612_);
lean_ctor_set(v_reuseFailAlloc_1676_, 1, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1671_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v___x_1669_);
lean_ctor_set(v___x_1610_, 0, v___x_1665_);
v___x_1671_ = v___x_1610_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1665_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v___x_1669_);
v___x_1671_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
lean_object* v___x_1673_; 
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 1, v___x_1671_);
lean_ctor_set(v___x_1606_, 0, v___x_1664_);
v___x_1673_ = v___x_1606_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v___x_1664_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v___x_1671_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
v_a_1587_ = v___x_1673_;
goto v___jp_1586_;
}
}
}
}
else
{
uint8_t v_tag_1677_; 
lean_dec_ref(v___x_1649_);
lean_del_object(v___x_1615_);
lean_dec(v_snd_1613_);
lean_dec(v_fst_1612_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
lean_dec(v_fst_1604_);
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1662_, v_tag_1677_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1680_; uint8_t v_tag_1681_; 
lean_dec_ref(v___x_1649_);
lean_del_object(v___x_1615_);
lean_dec(v_snd_1613_);
lean_dec(v_fst_1612_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
lean_dec(v_fst_1604_);
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_a_1680_ = lean_ctor_get(v___x_1652_, 0);
lean_inc(v_a_1680_);
lean_dec_ref_known(v___x_1652_, 1);
v_tag_1681_ = 1;
struct lean_results_1 _res = {v_a_1680_, v_tag_1681_};
return _res;
}
}
else
{
lean_object* v_a_1682_; uint8_t v_tag_1683_; 
lean_dec_ref(v___x_1649_);
lean_del_object(v___x_1615_);
lean_dec(v_snd_1613_);
lean_dec(v_fst_1612_);
lean_del_object(v___x_1610_);
lean_del_object(v___x_1606_);
lean_dec(v_fst_1604_);
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_a_1682_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1682_);
lean_dec_ref_known(v___x_1650_, 1);
v_tag_1683_ = 1;
struct lean_results_1 _res = {v_a_1682_, v_tag_1683_};
return _res;
}
}
default: 
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1687_; 
lean_inc_n(v___x_1618_, 2);
v___x_1684_ = l_Lean_Expr_app___override(v_fst_1604_, v___x_1618_);
v___x_1685_ = l_Lean_Expr_app___override(v_fst_1608_, v___x_1618_);
if (v_isShared_1616_ == 0)
{
v___x_1687_ = v___x_1615_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v_fst_1612_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v_snd_1613_);
v___x_1687_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1689_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v___x_1687_);
lean_ctor_set(v___x_1610_, 0, v___x_1685_);
v___x_1689_ = v___x_1610_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 1, v___x_1689_);
lean_ctor_set(v___x_1606_, 0, v___x_1684_);
v___x_1691_ = v___x_1606_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v___x_1684_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
v_a_1587_ = v___x_1691_;
goto v___jp_1586_;
}
}
}
}
}
}
}
}
}
v___jp_1586_:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_nat_add(v_a_1579_, v___x_1588_);
lean_dec(v_a_1579_);
v_a_1579_ = v___x_1589_;
v_b_1580_ = v_a_1587_;
goto _start;
}
v___jp_1592_:
{
if (lean_ptr_tag(v___y_1593_) == 0)
{
lean_object* v_a_1594_; 
v_a_1594_ = lean_ctor_get(v___y_1593_, 0);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___y_1593_, 1);
if (lean_obj_tag(v_a_1594_) == 0)
{
lean_object* v_a_1595_; uint8_t v_tag_1596_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_a_1595_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v_a_1594_, 1);
v_tag_1596_ = 0;
struct lean_results_1 _res = {v_a_1595_, v_tag_1596_};
return _res;
}
else
{
lean_object* v_a_1597_; 
v_a_1597_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_a_1597_);
lean_dec_ref_known(v_a_1594_, 1);
v_a_1587_ = v_a_1597_;
goto v___jp_1586_;
}
}
else
{
lean_object* v_a_1598_; uint8_t v_tag_1599_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_tacticName_1578_);
lean_dec(v_origTag_1577_);
v_a_1598_ = lean_ctor_get(v___y_1593_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v___y_1593_, 1);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v_a_1598_, v_tag_1599_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___boxed(lean_object* v_upperBound_1700_, lean_object* v_args_1701_, lean_object* v___x_1702_, lean_object* v_origTag_1703_, lean_object* v_tacticName_1704_, lean_object* v_a_1705_, lean_object* v_b_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v_res_1712_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg(v_upperBound_1700_, v_args_1701_, v___x_1702_, v_origTag_1703_, v_tacticName_1704_, v_a_1705_, v_b_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_);
v_res_1712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1712_, 0, _res.v0);
}
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
lean_dec_ref(v___x_1702_);
lean_dec_ref(v_args_1701_);
lean_dec(v_upperBound_1700_);
return v_res_1712_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3(void){
_start:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1716_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__2));
v___x_1717_ = lean_unsigned_to_nat(14u);
v___x_1718_ = lean_unsigned_to_nat(22u);
v___x_1719_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__1));
v___x_1720_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__0));
v___x_1721_ = l_mkPanicMessageWithDecl(v___x_1720_, v___x_1719_, v___x_1718_, v___x_1717_, v___x_1716_);
return v___x_1721_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6(void){
_start:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__5));
v___x_1727_ = l_Lean_stringToMessageData(v___x_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm(lean_object* v_tacticName_1728_, lean_object* v_origTag_1729_, lean_object* v_f_1730_, lean_object* v_args_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_){
_start:
{
lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1740_; lean_object* v___y_1745_; lean_object* v___y_1746_; lean_object* v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v_lower_1752_; lean_object* v_upper_1753_; uint8_t v___x_1761_; lean_object* v___x_1762_; lean_object* v___y_1763_; uint8_t v___y_1764_; 
v___x_1761_ = 0;
v___x_1762_ = lean_array_get_size(v_args_1731_);
lean_inc_ref(v_f_1730_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1730_, v___x_1762_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1763_ = _res.v0;
v___y_1764_ = _res.v1;
}
if (v___y_1764_ == 0)
{
lean_object* v___y_1765_; uint8_t v___y_1766_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKindsForArgZero(v___y_1763_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
if (v___y_1766_ == 0)
{
uint8_t v___x_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; 
v___x_1767_ = 0;
lean_inc_ref(v_f_1730_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpCore_x3f(v_f_1730_, v___y_1763_, v___y_1765_, v___x_1767_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
if (v___y_1769_ == 0)
{
if (lean_obj_tag(v___y_1768_) == 1)
{
lean_object* v_val_1770_; lean_object* v_proof_1771_; lean_object* v_argKinds_1772_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1777_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v_val_1770_ = lean_ctor_get(v___y_1768_, 0);
lean_inc(v_val_1770_);
lean_dec_ref_known(v___y_1768_, 1);
v_proof_1771_ = lean_ctor_get(v_val_1770_, 1);
lean_inc_ref(v_proof_1771_);
v_argKinds_1772_ = lean_ctor_get(v_val_1770_, 2);
lean_inc_ref(v_argKinds_1772_);
lean_dec(v_val_1770_);
v___x_1792_ = lean_unsigned_to_nat(0u);
v___x_1793_ = lean_box(v___x_1761_);
v___x_1794_ = lean_array_get(v___x_1793_, v_argKinds_1772_, v___x_1792_);
lean_dec(v___x_1793_);
v___x_1795_ = lean_unbox(v___x_1794_);
lean_dec(v___x_1794_);
if (v___x_1795_ == 2)
{
v___y_1774_ = v_a_1732_;
v___y_1775_ = v_a_1733_;
v___y_1776_ = v_a_1734_;
v___y_1777_ = v_a_1735_;
goto v___jp_1773_;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; uint8_t v_tag_1803_; 
lean_dec_ref(v_argKinds_1772_);
lean_dec_ref(v_proof_1771_);
lean_dec_ref(v_args_1731_);
lean_dec_ref(v_f_1730_);
lean_dec(v_origTag_1729_);
v___x_1796_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3);
v___x_1797_ = l_Lean_stringToMessageData(v_tacticName_1728_);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
v___x_1799_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg___closed__1);
v___x_1800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1798_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_1800_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
v_tag_1803_ = 1;
struct lean_results_1 _res = {v___y_1801_, v_tag_1803_};
return _res;
}
v___jp_1773_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; 
v___x_1778_ = lean_array_get_size(v_argKinds_1772_);
v___x_1779_ = lean_unsigned_to_nat(0u);
v___x_1780_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__4));
v___x_1781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1781_, 0, v_proof_1771_);
lean_ctor_set(v___x_1781_, 1, v___x_1780_);
v___x_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1782_, 0, v_f_1730_);
lean_ctor_set(v___x_1782_, 1, v___x_1781_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg(v___x_1778_, v_args_1731_, v_argKinds_1772_, v_origTag_1729_, v_tacticName_1728_, v___x_1779_, v___x_1782_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
lean_dec_ref(v_argKinds_1772_);
if (v___y_1784_ == 0)
{
lean_object* v_snd_1785_; lean_object* v_snd_1786_; lean_object* v_fst_1787_; lean_object* v_fst_1788_; lean_object* v_snd_1789_; uint8_t v___x_1790_; 
v_snd_1785_ = lean_ctor_get(v___y_1783_, 1);
lean_inc(v_snd_1785_);
lean_dec(v___y_1783_);
v_snd_1786_ = lean_ctor_get(v_snd_1785_, 1);
lean_inc(v_snd_1786_);
v_fst_1787_ = lean_ctor_get(v_snd_1785_, 0);
lean_inc(v_fst_1787_);
lean_dec(v_snd_1785_);
v_fst_1788_ = lean_ctor_get(v_snd_1786_, 0);
lean_inc(v_fst_1788_);
v_snd_1789_ = lean_ctor_get(v_snd_1786_, 1);
lean_inc(v_snd_1789_);
lean_dec(v_snd_1786_);
v___x_1790_ = lean_nat_dec_le(v___x_1778_, v___x_1779_);
if (v___x_1790_ == 0)
{
v___y_1745_ = v_fst_1788_;
v___y_1746_ = v___y_1776_;
v___y_1747_ = v___y_1774_;
v___y_1748_ = v_snd_1789_;
v___y_1749_ = v___y_1775_;
v___y_1750_ = v___y_1777_;
v___y_1751_ = v_fst_1787_;
v_lower_1752_ = v___x_1778_;
v_upper_1753_ = v___x_1762_;
goto v___jp_1744_;
}
else
{
v___y_1745_ = v_fst_1788_;
v___y_1746_ = v___y_1776_;
v___y_1747_ = v___y_1774_;
v___y_1748_ = v_snd_1789_;
v___y_1749_ = v___y_1775_;
v___y_1750_ = v___y_1777_;
v___y_1751_ = v_fst_1787_;
v_lower_1752_ = v___x_1779_;
v_upper_1753_ = v___x_1762_;
goto v___jp_1744_;
}
}
else
{
uint8_t v_tag_1791_; 
lean_dec_ref(v_args_1731_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1791_};
return _res;
}
}
}
else
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
lean_dec(v___y_1768_);
lean_dec_ref(v_args_1731_);
lean_dec_ref(v_f_1730_);
lean_dec(v_origTag_1729_);
v___x_1804_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3);
v___x_1805_ = l_Lean_stringToMessageData(v_tacticName_1728_);
v___x_1806_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1804_);
lean_ctor_set(v___x_1806_, 1, v___x_1805_);
v___x_1807_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__6);
v___x_1808_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1808_, 0, v___x_1806_);
lean_ctor_set(v___x_1808_, 1, v___x_1807_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_1808_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
}
}
else
{
uint8_t v_tag_1811_; 
lean_dec_ref(v_args_1731_);
lean_dec_ref(v_f_1730_);
lean_dec(v_origTag_1729_);
lean_dec_ref(v_tacticName_1728_);
v_tag_1811_ = 1;
struct lean_results_1 _res = {v___y_1768_, v_tag_1811_};
return _res;
}
}
else
{
uint8_t v_tag_1812_; 
lean_dec(v___y_1763_);
lean_dec_ref(v_args_1731_);
lean_dec_ref(v_f_1730_);
lean_dec(v_origTag_1729_);
lean_dec_ref(v_tacticName_1728_);
v_tag_1812_ = 1;
struct lean_results_1 _res = {v___y_1765_, v_tag_1812_};
return _res;
}
}
else
{
uint8_t v_tag_1813_; 
lean_dec_ref(v_args_1731_);
lean_dec_ref(v_f_1730_);
lean_dec(v_origTag_1729_);
lean_dec_ref(v_tacticName_1728_);
v_tag_1813_ = 1;
struct lean_results_1 _res = {v___y_1763_, v_tag_1813_};
return _res;
}
v___jp_1737_:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___y_1740_);
lean_ctor_set(v___x_1741_, 1, v___y_1739_);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___y_1738_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___x_1742_, v_tag_1743_};
return _res;
}
v___jp_1744_:
{
lean_object* v___x_1754_; lean_object* v___y_1755_; uint8_t v___y_1756_; 
v___x_1754_ = l_Array_toSubarray___redArg(v_args_1731_, v_lower_1752_, v_upper_1753_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__0___redArg(v___x_1754_, v___y_1751_, v___y_1747_, v___y_1749_, v___y_1746_, v___y_1750_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
if (v___y_1756_ == 0)
{
if (!lean_is_scalar(v___y_1745_))
{
lean_object* v_val_1759_; 
v_val_1759_ = lean_ctor_get(v___y_1745_, 0);
lean_inc(v_val_1759_);
lean_dec_ref_known(v___y_1745_, 1);
v___y_1738_ = v___y_1755_;
v___y_1739_ = v___y_1748_;
v___y_1740_ = v_val_1759_;
goto v___jp_1737_;
}
else
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___closed__3);
v___x_1758_ = l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__0(v___x_1757_);
v___y_1738_ = v___y_1755_;
v___y_1739_ = v___y_1748_;
v___y_1740_ = v___x_1758_;
goto v___jp_1737_;
}
}
else
{
uint8_t v_tag_1760_; 
lean_dec(v___y_1748_);
lean_dec(v___y_1745_);
v_tag_1760_ = 1;
struct lean_results_1 _res = {v___y_1755_, v_tag_1760_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm___boxed(lean_object* v_tacticName_1814_, lean_object* v_origTag_1815_, lean_object* v_f_1816_, lean_object* v_args_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v_res_1823_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm(v_tacticName_1814_, v_origTag_1815_, v_f_1816_, v_args_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_);
v_res_1823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1823_, 0, _res.v0);
}
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
return v_res_1823_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1(lean_object* v_upperBound_1824_, lean_object* v_args_1825_, lean_object* v___x_1826_, lean_object* v_origTag_1827_, lean_object* v_tacticName_1828_, lean_object* v_inst_1829_, lean_object* v_R_1830_, lean_object* v_a_1831_, lean_object* v_b_1832_, lean_object* v_c_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___redArg(v_upperBound_1824_, v_args_1825_, v___x_1826_, v_origTag_1827_, v_tacticName_1828_, v_a_1831_, v_b_1832_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1___boxed(lean_object* v_upperBound_1841_, lean_object* v_args_1842_, lean_object* v___x_1843_, lean_object* v_origTag_1844_, lean_object* v_tacticName_1845_, lean_object* v_inst_1846_, lean_object* v_R_1847_, lean_object* v_a_1848_, lean_object* v_b_1849_, lean_object* v_c_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
lean_object* v_res_1856_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm_spec__1(v_upperBound_1841_, v_args_1842_, v___x_1843_, v_origTag_1844_, v_tacticName_1845_, v_inst_1846_, v_R_1847_, v_a_1848_, v_b_1849_, v_c_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec_ref(v___x_1843_);
lean_dec_ref(v_args_1842_);
lean_dec(v_upperBound_1841_);
return v_res_1856_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1(lean_object* v_msg_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_){
_start:
{
lean_object* v___f_1863_; lean_object* v___x_3548__overap_1864_; lean_object* v___x_1865_; 
v___f_1863_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__1___closed__0));
v___x_3548__overap_1864_ = lean_panic_fn_borrowed(v___f_1863_, v_msg_1857_);
lean_inc(v___y_1861_);
lean_inc_ref(v___y_1860_);
lean_inc(v___y_1859_);
lean_inc_ref(v___y_1858_);
v___x_1865_ = lean_apply_5(v___x_3548__overap_1864_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1865_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1865_);
lean_dec_ref(v___x_1865_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1___boxed(lean_object* v_msg_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v_res_1872_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1(v_msg_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1872_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
return v_res_1872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0(lean_object* v_binderType_1876_, lean_object* v_body_1877_, lean_object* v_mvarId_1878_, uint8_t v_domain_1879_, uint8_t v___x_1880_, lean_object* v_binderName_1881_, lean_object* v_tacticName_1882_, lean_object* v_rhs_1883_, lean_object* v_arg_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v___y_1890_; uint8_t v___y_1891_; 
lean_inc_ref(v_binderType_1876_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1876_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
if (v___y_1891_ == 0)
{
lean_object* v___x_1892_; lean_object* v___y_1893_; uint8_t v___y_1894_; 
v___x_1892_ = lean_expr_instantiate1(v_body_1877_, v_arg_1884_);
lean_inc(v_mvarId_1878_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1878_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
if (v___y_1894_ == 0)
{
lean_object* v___y_1895_; uint8_t v___y_1896_; 
lean_inc_ref(v___x_1892_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v___x_1892_, v___y_1893_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1895_ = _res.v0;
v___y_1896_ = _res.v1;
}
if (v___y_1896_ == 0)
{
lean_object* v_fst_1897_; lean_object* v_snd_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1939_; 
v_fst_1897_ = lean_ctor_get(v___y_1895_, 0);
v_snd_1898_ = lean_ctor_get(v___y_1895_, 1);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___y_1895_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1900_ = v___y_1895_;
v_isShared_1901_ = v_isSharedCheck_1939_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_snd_1898_);
lean_inc(v_fst_1897_);
lean_dec(v___y_1895_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1939_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___y_1902_; uint8_t v___y_1903_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_1892_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1902_ = _res.v0;
v___y_1903_ = _res.v1;
}
if (v___y_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v___x_1904_ = lean_unsigned_to_nat(1u);
v___x_1905_ = lean_mk_empty_array_with_capacity(v___x_1904_);
v___x_1906_ = lean_array_push(v___x_1905_, v_arg_1884_);
v___x_1907_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1906_, v_fst_1897_, v_domain_1879_, v___x_1880_, v_domain_1879_, v___x_1880_, v___x_1907_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
lean_object* v___y_1910_; uint8_t v___y_1911_; 
lean_inc(v_snd_1898_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1906_, v_snd_1898_, v_domain_1879_, v___x_1880_, v_domain_1879_, v___x_1880_, v___x_1907_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1910_ = _res.v0;
v___y_1911_ = _res.v1;
}
lean_dec_ref(v___x_1906_);
if (v___y_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1915_; 
v___x_1912_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__1));
v___x_1913_ = lean_box(0);
if (v_isShared_1901_ == 0)
{
lean_ctor_set_tag(v___x_1900_, 1);
lean_ctor_set(v___x_1900_, 1, v___x_1913_);
lean_ctor_set(v___x_1900_, 0, v___y_1902_);
v___x_1915_ = v___x_1900_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___y_1902_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v___x_1913_);
v___x_1915_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; uint8_t v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
v___x_1916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___y_1890_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v___x_1917_ = l_Lean_Expr_const___override(v___x_1912_, v___x_1916_);
v___x_1918_ = 0;
lean_inc_ref(v_binderType_1876_);
v___x_1919_ = l_Lean_Expr_lam___override(v_binderName_1881_, v_binderType_1876_, v_body_1877_, v___x_1918_);
v___x_1920_ = lean_unsigned_to_nat(4u);
v___x_1921_ = lean_mk_empty_array_with_capacity(v___x_1920_);
v___x_1922_ = lean_array_push(v___x_1921_, v_binderType_1876_);
v___x_1923_ = lean_array_push(v___x_1922_, v___x_1919_);
v___x_1924_ = lean_array_push(v___x_1923_, v___y_1908_);
v___x_1925_ = lean_array_push(v___x_1924_, v___y_1910_);
v___x_1926_ = l_Lean_mkAppN(v___x_1917_, v___x_1925_);
lean_dec_ref(v___x_1925_);
lean_inc_ref(v___x_1926_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(v_tacticName_1882_, v_rhs_1883_, v___x_1926_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
lean_object* v___y_1929_; uint8_t v___y_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; uint8_t v_tag_1933_; 
lean_dec(v___y_1927_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_1878_, v___x_1926_, v___y_1886_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
lean_dec(v___y_1929_);
v___x_1931_ = l_Lean_Expr_mvarId_x21(v_snd_1898_);
lean_dec(v_snd_1898_);
v___x_1932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v___x_1913_);
v_tag_1933_ = 0;
struct lean_results_1 _res = {v___x_1932_, v_tag_1933_};
return _res;
}
else
{
uint8_t v_tag_1934_; 
lean_dec_ref(v___x_1926_);
lean_dec(v_snd_1898_);
lean_dec(v_mvarId_1878_);
v_tag_1934_ = 1;
struct lean_results_1 _res = {v___y_1927_, v_tag_1934_};
return _res;
}
}
}
else
{
uint8_t v_tag_1936_; 
lean_dec(v___y_1908_);
lean_dec(v___y_1902_);
lean_del_object(v___x_1900_);
lean_dec(v_snd_1898_);
lean_dec(v___y_1890_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___y_1910_, v_tag_1936_};
return _res;
}
}
else
{
uint8_t v_tag_1937_; 
lean_dec_ref(v___x_1906_);
lean_dec(v___y_1902_);
lean_del_object(v___x_1900_);
lean_dec(v_snd_1898_);
lean_dec(v___y_1890_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1908_, v_tag_1937_};
return _res;
}
}
else
{
uint8_t v_tag_1938_; 
lean_del_object(v___x_1900_);
lean_dec(v_snd_1898_);
lean_dec(v_fst_1897_);
lean_dec(v___y_1890_);
lean_dec_ref(v_arg_1884_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1938_ = 1;
struct lean_results_1 _res = {v___y_1902_, v_tag_1938_};
return _res;
}
}
}
else
{
uint8_t v_tag_1940_; 
lean_dec_ref(v___x_1892_);
lean_dec(v___y_1890_);
lean_dec_ref(v_arg_1884_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1940_ = 1;
struct lean_results_1 _res = {v___y_1895_, v_tag_1940_};
return _res;
}
}
else
{
uint8_t v_tag_1941_; 
lean_dec_ref(v___x_1892_);
lean_dec(v___y_1890_);
lean_dec_ref(v_arg_1884_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1893_, v_tag_1941_};
return _res;
}
}
else
{
uint8_t v_tag_1942_; 
lean_dec_ref(v_arg_1884_);
lean_dec_ref(v_rhs_1883_);
lean_dec_ref(v_tacticName_1882_);
lean_dec(v_binderName_1881_);
lean_dec(v_mvarId_1878_);
lean_dec_ref(v_body_1877_);
lean_dec_ref(v_binderType_1876_);
v_tag_1942_ = 1;
struct lean_results_1 _res = {v___y_1890_, v_tag_1942_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___boxed(lean_object* v_binderType_1943_, lean_object* v_body_1944_, lean_object* v_mvarId_1945_, lean_object* v_domain_1946_, lean_object* v___x_1947_, lean_object* v_binderName_1948_, lean_object* v_tacticName_1949_, lean_object* v_rhs_1950_, lean_object* v_arg_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
uint8_t v_domain_boxed_1957_; uint8_t v___x_3900__boxed_1958_; lean_object* v_res_1959_; 
v_domain_boxed_1957_ = lean_unbox(v_domain_1946_);
v___x_3900__boxed_1958_ = lean_unbox(v___x_1947_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0(v_binderType_1943_, v_body_1944_, v_mvarId_1945_, v_domain_boxed_1957_, v___x_3900__boxed_1958_, v_binderName_1948_, v_tacticName_1949_, v_rhs_1950_, v_arg_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v_res_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1959_, 0, _res.v0);
}
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
return v_res_1959_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0(lean_object* v_k_1960_, lean_object* v_b_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_){
_start:
{
lean_object* v___x_1967_; 
lean_inc(v___y_1965_);
lean_inc_ref(v___y_1964_);
lean_inc(v___y_1963_);
lean_inc_ref(v___y_1962_);
v___x_1967_ = lean_apply_6(v_k_1960_, v_b_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1967_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1967_);
lean_dec_ref(v___x_1967_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_1968_, lean_object* v_b_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v_res_1975_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0(v_k_1968_, v_b_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_);
v_res_1975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1975_, 0, _res.v0);
}
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg(lean_object* v_name_1976_, uint8_t v_bi_1977_, lean_object* v_type_1978_, lean_object* v_k_1979_, uint8_t v_kind_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v___f_1986_; lean_object* v___y_1987_; uint8_t v___y_1988_; 
v___f_1986_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1986_, 0, v_k_1979_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1976_, v_bi_1977_, v_type_1978_, v___f_1986_, v_kind_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
uint8_t v_tag_1989_; 
v_tag_1989_ = 0;
struct lean_results_1 _res = {v___y_1987_, v_tag_1989_};
return _res;
}
else
{
uint8_t v_tag_1990_; 
v_tag_1990_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_1990_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg___boxed(lean_object* v_name_1991_, lean_object* v_bi_1992_, lean_object* v_type_1993_, lean_object* v_k_1994_, lean_object* v_kind_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_){
_start:
{
uint8_t v_bi_boxed_2001_; uint8_t v_kind_boxed_2002_; lean_object* v_res_2003_; 
v_bi_boxed_2001_ = lean_unbox(v_bi_1992_);
v_kind_boxed_2002_ = lean_unbox(v_kind_1995_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg(v_name_1991_, v_bi_boxed_2001_, v_type_1993_, v_k_1994_, v_kind_boxed_2002_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
v_res_2003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2003_, 0, _res.v0);
}
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
return v_res_2003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(lean_object* v_name_2004_, lean_object* v_type_2005_, lean_object* v_k_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
uint8_t v___x_2012_; uint8_t v___x_2013_; 
v___x_2012_ = 0;
v___x_2013_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg(v_name_2004_, v___x_2012_, v_type_2005_, v_k_2006_, v___x_2013_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg___boxed(lean_object* v_name_2016_, lean_object* v_type_2017_, lean_object* v_k_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_){
_start:
{
lean_object* v_res_2024_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(v_name_2016_, v_type_2017_, v_k_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_);
v_res_2024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2024_, 0, _res.v0);
}
lean_dec(v___y_2022_);
lean_dec_ref(v___y_2021_);
lean_dec(v___y_2020_);
lean_dec_ref(v___y_2019_);
return v_res_2024_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1(void){
_start:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2026_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgForall___closed__0));
v___x_2027_ = l_Lean_stringToMessageData(v___x_2026_);
return v___x_2027_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5(void){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2032_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__2));
v___x_2033_ = lean_unsigned_to_nat(33u);
v___x_2034_ = lean_unsigned_to_nat(158u);
v___x_2035_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgForall___closed__4));
v___x_2036_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrThm_spec__2___redArg___lam__0___closed__0));
v___x_2037_ = l_mkPanicMessageWithDecl(v___x_2036_, v___x_2035_, v___x_2034_, v___x_2033_, v___x_2032_);
return v___x_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgForall(lean_object* v_tacticName_2038_, uint8_t v_domain_2039_, lean_object* v_mvarId_2040_, lean_object* v_lhs_2041_, lean_object* v_rhs_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_){
_start:
{
if (lean_ptr_tag(v_lhs_2041_) == 7)
{
if (v_domain_2039_ == 0)
{
lean_object* v_binderName_2056_; lean_object* v_binderType_2057_; lean_object* v_body_2058_; uint8_t v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___f_2062_; lean_object* v___y_2063_; uint8_t v___y_2064_; 
v_binderName_2056_ = lean_ctor_get(v_lhs_2041_, 0);
lean_inc_n(v_binderName_2056_, 2);
v_binderType_2057_ = lean_ctor_get(v_lhs_2041_, 1);
lean_inc_ref_n(v_binderType_2057_, 2);
v_body_2058_ = lean_ctor_get(v_lhs_2041_, 2);
lean_inc_ref(v_body_2058_);
lean_dec_ref_known(v_lhs_2041_, 3);
v___x_2059_ = 1;
v___x_2060_ = lean_box(v_domain_2039_);
v___x_2061_ = lean_box(v___x_2059_);
v___f_2062_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___boxed), 14, 8);
lean_closure_set(v___f_2062_, 0, v_binderType_2057_);
lean_closure_set(v___f_2062_, 1, v_body_2058_);
lean_closure_set(v___f_2062_, 2, v_mvarId_2040_);
lean_closure_set(v___f_2062_, 3, v___x_2060_);
lean_closure_set(v___f_2062_, 4, v___x_2061_);
lean_closure_set(v___f_2062_, 5, v_binderName_2056_);
lean_closure_set(v___f_2062_, 6, v_tacticName_2038_);
lean_closure_set(v___f_2062_, 7, v_rhs_2042_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v_binderName_2056_, v_a_2045_, v_a_2046_);
v___y_2063_ = _res.v0;
v___y_2064_ = _res.v1;
}
if (v___y_2064_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(v___y_2063_, v_binderType_2057_, v___f_2062_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
}
else
{
uint8_t v_tag_2067_; 
lean_dec_ref(v___f_2062_);
lean_dec_ref(v_binderType_2057_);
v_tag_2067_ = 1;
struct lean_results_1 _res = {v___y_2063_, v_tag_2067_};
return _res;
}
}
else
{
lean_object* v_binderName_2068_; lean_object* v_binderType_2069_; lean_object* v_body_2070_; uint8_t v_binderInfo_2071_; uint8_t v___x_2072_; 
v_binderName_2068_ = lean_ctor_get(v_lhs_2041_, 0);
lean_inc(v_binderName_2068_);
v_binderType_2069_ = lean_ctor_get(v_lhs_2041_, 1);
lean_inc_ref(v_binderType_2069_);
v_body_2070_ = lean_ctor_get(v_lhs_2041_, 2);
lean_inc_ref(v_body_2070_);
v_binderInfo_2071_ = lean_ctor_get_uint8(v_lhs_2041_, sizeof(void*)*3 + 8);
v___x_2072_ = l_Lean_Expr_hasLooseBVars(v_body_2070_);
if (v___x_2072_ == 0)
{
lean_object* v___y_2073_; uint8_t v___y_2074_; 
lean_dec_ref_known(v_lhs_2041_, 3);
lean_inc(v_mvarId_2040_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2040_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2073_ = _res.v0;
v___y_2074_ = _res.v1;
}
if (v___y_2074_ == 0)
{
lean_object* v___y_2075_; uint8_t v___y_2076_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v_binderType_2069_, v___y_2073_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
lean_object* v_fst_2077_; lean_object* v_snd_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2105_; 
v_fst_2077_ = lean_ctor_get(v___y_2075_, 0);
v_snd_2078_ = lean_ctor_get(v___y_2075_, 1);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___y_2075_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2080_ = v___y_2075_;
v_isShared_2081_ = v_isSharedCheck_2105_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_snd_2078_);
lean_inc(v_fst_2077_);
lean_dec(v___y_2075_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2105_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___y_2082_; uint8_t v___y_2083_; 
lean_inc_ref(v_body_2070_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_body_2070_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2082_ = _res.v0;
v___y_2083_ = _res.v1;
}
if (v___y_2083_ == 0)
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___y_2089_; uint8_t v___y_2090_; 
v___x_2084_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__3));
v___x_2085_ = lean_unsigned_to_nat(2u);
v___x_2086_ = lean_mk_empty_array_with_capacity(v___x_2085_);
lean_inc(v_snd_2078_);
v___x_2087_ = lean_array_push(v___x_2086_, v_snd_2078_);
v___x_2088_ = lean_array_push(v___x_2087_, v___y_2082_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2084_, v___x_2088_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2089_ = _res.v0;
v___y_2090_ = _res.v1;
}
if (v___y_2090_ == 0)
{
lean_object* v___y_2091_; uint8_t v___y_2092_; lean_object* v___x_2093_; lean_object* v___y_2094_; uint8_t v___y_2095_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_2040_, v___y_2089_, v_a_2044_);
v___y_2091_ = _res.v0;
v___y_2092_ = _res.v1;
}
lean_dec(v___y_2091_);
v___x_2093_ = l_Lean_Expr_forallE___override(v_binderName_2068_, v_fst_2077_, v_body_2070_, v_binderInfo_2071_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v_tacticName_2038_, v_rhs_2042_, v___x_2093_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2094_ = _res.v0;
v___y_2095_ = _res.v1;
}
if (v___y_2095_ == 0)
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2099_; 
lean_dec(v___y_2094_);
v___x_2096_ = l_Lean_Expr_mvarId_x21(v_snd_2078_);
lean_dec(v_snd_2078_);
v___x_2097_ = lean_box(0);
if (v_isShared_2081_ == 0)
{
lean_ctor_set_tag(v___x_2080_, 1);
lean_ctor_set(v___x_2080_, 1, v___x_2097_);
lean_ctor_set(v___x_2080_, 0, v___x_2096_);
v___x_2099_ = v___x_2080_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2101_, 1, v___x_2097_);
v___x_2099_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
uint8_t v_tag_2100_; 
v_tag_2100_ = 0;
struct lean_results_1 _res = {v___x_2099_, v_tag_2100_};
return _res;
}
}
else
{
uint8_t v_tag_2102_; 
lean_del_object(v___x_2080_);
lean_dec(v_snd_2078_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2094_, v_tag_2102_};
return _res;
}
}
else
{
uint8_t v_tag_2103_; 
lean_del_object(v___x_2080_);
lean_dec(v_snd_2078_);
lean_dec(v_fst_2077_);
lean_dec_ref(v_body_2070_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2089_, v_tag_2103_};
return _res;
}
}
else
{
uint8_t v_tag_2104_; 
lean_del_object(v___x_2080_);
lean_dec(v_snd_2078_);
lean_dec(v_fst_2077_);
lean_dec_ref(v_body_2070_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___y_2082_, v_tag_2104_};
return _res;
}
}
}
else
{
uint8_t v_tag_2106_; 
lean_dec_ref(v_body_2070_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2106_ = 1;
struct lean_results_1 _res = {v___y_2075_, v_tag_2106_};
return _res;
}
}
else
{
uint8_t v_tag_2107_; 
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2107_ = 1;
struct lean_results_1 _res = {v___y_2073_, v_tag_2107_};
return _res;
}
}
else
{
lean_object* v___y_2108_; uint8_t v___y_2109_; 
lean_inc_ref(v_body_2070_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_2070_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2108_ = _res.v0;
v___y_2109_ = _res.v1;
}
if (v___y_2109_ == 0)
{
uint8_t v___x_2110_; 
v___x_2110_ = lean_unbox(v___y_2108_);
lean_dec(v___y_2108_);
if (v___x_2110_ == 0)
{
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref_known(v_lhs_2041_, 3);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
goto v___jp_2048_;
}
else
{
lean_object* v___y_2111_; uint8_t v___y_2112_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_lhs_2041_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
if (v___y_2112_ == 0)
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_unbox(v___y_2111_);
lean_dec(v___y_2111_);
if (v___x_2113_ == 0)
{
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
goto v___jp_2048_;
}
else
{
lean_object* v___y_2114_; uint8_t v___y_2115_; 
lean_inc(v_mvarId_2040_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2040_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2114_ = _res.v0;
v___y_2115_ = _res.v1;
}
if (v___y_2115_ == 0)
{
lean_object* v___y_2116_; uint8_t v___y_2117_; 
lean_inc_ref(v_binderType_2069_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v_binderType_2069_, v___y_2114_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2116_ = _res.v0;
v___y_2117_ = _res.v1;
}
if (v___y_2117_ == 0)
{
lean_object* v_snd_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2143_; 
v_snd_2118_ = lean_ctor_get(v___y_2116_, 1);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___y_2116_);
if (v_isSharedCheck_2143_ == 0)
{
lean_object* v_unused_2144_; 
v_unused_2144_ = lean_ctor_get(v___y_2116_, 0);
lean_dec(v_unused_2144_);
v___x_2120_ = v___y_2116_;
v_isShared_2121_ = v_isSharedCheck_2143_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_snd_2118_);
lean_dec(v___y_2116_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2143_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; uint8_t v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___y_2129_; uint8_t v___y_2130_; 
v___x_2122_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgForall___closed__3));
v___x_2123_ = 0;
v___x_2124_ = l_Lean_Expr_lam___override(v_binderName_2068_, v_binderType_2069_, v_body_2070_, v___x_2123_);
v___x_2125_ = lean_unsigned_to_nat(2u);
v___x_2126_ = lean_mk_empty_array_with_capacity(v___x_2125_);
lean_inc(v_snd_2118_);
v___x_2127_ = lean_array_push(v___x_2126_, v_snd_2118_);
v___x_2128_ = lean_array_push(v___x_2127_, v___x_2124_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2122_, v___x_2128_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2129_ = _res.v0;
v___y_2130_ = _res.v1;
}
if (v___y_2130_ == 0)
{
lean_object* v___y_2131_; uint8_t v___y_2132_; 
lean_inc(v___y_2129_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(v_tacticName_2038_, v_rhs_2042_, v___y_2129_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
lean_object* v___y_2133_; uint8_t v___y_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2138_; 
lean_dec(v___y_2131_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_2040_, v___y_2129_, v_a_2044_);
v___y_2133_ = _res.v0;
v___y_2134_ = _res.v1;
}
lean_dec(v___y_2133_);
v___x_2135_ = l_Lean_Expr_mvarId_x21(v_snd_2118_);
lean_dec(v_snd_2118_);
v___x_2136_ = lean_box(0);
if (v_isShared_2121_ == 0)
{
lean_ctor_set_tag(v___x_2120_, 1);
lean_ctor_set(v___x_2120_, 1, v___x_2136_);
lean_ctor_set(v___x_2120_, 0, v___x_2135_);
v___x_2138_ = v___x_2120_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2135_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___x_2136_);
v___x_2138_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
uint8_t v_tag_2139_; 
v_tag_2139_ = 0;
struct lean_results_1 _res = {v___x_2138_, v_tag_2139_};
return _res;
}
}
else
{
uint8_t v_tag_2141_; 
lean_dec(v___y_2129_);
lean_del_object(v___x_2120_);
lean_dec(v_snd_2118_);
lean_dec(v_mvarId_2040_);
v_tag_2141_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2141_};
return _res;
}
}
else
{
uint8_t v_tag_2142_; 
lean_del_object(v___x_2120_);
lean_dec(v_snd_2118_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2142_ = 1;
struct lean_results_1 _res = {v___y_2129_, v_tag_2142_};
return _res;
}
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2116_, v_tag_2145_};
return _res;
}
}
else
{
uint8_t v_tag_2146_; 
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___y_2114_, v_tag_2146_};
return _res;
}
}
}
else
{
uint8_t v_tag_2147_; 
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2147_ = 1;
struct lean_results_1 _res = {v___y_2111_, v_tag_2147_};
return _res;
}
}
}
else
{
uint8_t v_tag_2148_; 
lean_dec_ref(v_body_2070_);
lean_dec_ref(v_binderType_2069_);
lean_dec(v_binderName_2068_);
lean_dec_ref_known(v_lhs_2041_, 3);
lean_dec_ref(v_rhs_2042_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2108_, v_tag_2148_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2149_; 
lean_dec_ref(v_rhs_2042_);
lean_dec_ref(v_lhs_2041_);
lean_dec(v_mvarId_2040_);
lean_dec_ref(v_tacticName_2038_);
v___x_2149_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5, &l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5_once, _init_l_Lean_Elab_Tactic_Conv_congrArgForall___closed__5);
return l_panic___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__1(v___x_2149_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
}
v___jp_2048_:
{
lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2049_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof___closed__3);
v___x_2050_ = l_Lean_stringToMessageData(v_tacticName_2038_);
v___x_2051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2049_);
lean_ctor_set(v___x_2051_, 1, v___x_2050_);
v___x_2052_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1, &l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_congrArgForall___closed__1);
v___x_2053_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2051_);
lean_ctor_set(v___x_2053_, 1, v___x_2052_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2053_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgForall___boxed(lean_object* v_tacticName_2152_, lean_object* v_domain_2153_, lean_object* v_mvarId_2154_, lean_object* v_lhs_2155_, lean_object* v_rhs_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_){
_start:
{
uint8_t v_domain_boxed_2162_; lean_object* v_res_2163_; 
v_domain_boxed_2162_ = lean_unbox(v_domain_2153_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrArgForall(v_tacticName_2152_, v_domain_boxed_2162_, v_mvarId_2154_, v_lhs_2155_, v_rhs_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_);
v_res_2163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2163_, 0, _res.v0);
}
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec_ref(v_a_2157_);
return v_res_2163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0(lean_object* v_00_u03b1_2164_, lean_object* v_name_2165_, uint8_t v_bi_2166_, lean_object* v_type_2167_, lean_object* v_k_2168_, uint8_t v_kind_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___redArg(v_name_2165_, v_bi_2166_, v_type_2167_, v_k_2168_, v_kind_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2177_, lean_object* v_name_2178_, lean_object* v_bi_2179_, lean_object* v_type_2180_, lean_object* v_k_2181_, lean_object* v_kind_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_){
_start:
{
uint8_t v_bi_boxed_2188_; uint8_t v_kind_boxed_2189_; lean_object* v_res_2190_; 
v_bi_boxed_2188_ = lean_unbox(v_bi_2179_);
v_kind_boxed_2189_ = lean_unbox(v_kind_2182_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0(v_00_u03b1_2177_, v_name_2178_, v_bi_boxed_2188_, v_type_2180_, v_k_2181_, v_kind_boxed_2189_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_);
v_res_2190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2190_, 0, _res.v0);
}
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
return v_res_2190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0(lean_object* v_00_u03b1_2191_, lean_object* v_name_2192_, lean_object* v_type_2193_, lean_object* v_k_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(v_name_2192_, v_type_2193_, v_k_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___boxed(lean_object* v_00_u03b1_2202_, lean_object* v_name_2203_, lean_object* v_type_2204_, lean_object* v_k_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_){
_start:
{
lean_object* v_res_2211_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0(v_00_u03b1_2202_, v_name_2203_, v_type_2204_, v_k_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_);
v_res_2211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2211_, 0, _res.v0);
}
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__0(lean_object* v_a_2212_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_nat_to_int(v_a_2212_);
return v___x_2213_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__0));
v___x_2216_ = l_Lean_stringToMessageData(v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0(lean_object* v_snd_2217_, lean_object* v_a_2218_, lean_object* v_____r_2219_, lean_object* v_fType_2220_, lean_object* v_j_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
if (lean_ptr_tag(v_fType_2220_) == 7)
{
lean_object* v_body_2227_; uint8_t v_binderInfo_2228_; uint8_t v___x_2229_; 
v_body_2227_ = lean_ctor_get(v_fType_2220_, 2);
lean_inc_ref(v_body_2227_);
v_binderInfo_2228_ = lean_ctor_get_uint8(v_fType_2220_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_fType_2220_, 3);
v___x_2229_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_2228_);
if (v___x_2229_ == 0)
{
lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; uint8_t v_tag_2233_; 
lean_dec(v_a_2218_);
lean_inc(v_j_2221_);
v___x_2230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2230_, 0, v_j_2221_);
lean_ctor_set(v___x_2230_, 1, v_snd_2217_);
v___x_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2231_, 0, v_body_2227_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
v___x_2232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2231_);
v_tag_2233_ = 0;
struct lean_results_1 _res = {v___x_2232_, v_tag_2233_};
return _res;
}
else
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; uint8_t v_tag_2238_; 
v___x_2234_ = lean_array_push(v_snd_2217_, v_a_2218_);
lean_inc(v_j_2221_);
v___x_2235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2235_, 0, v_j_2221_);
lean_ctor_set(v___x_2235_, 1, v___x_2234_);
v___x_2236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2236_, 0, v_body_2227_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2237_, 0, v___x_2236_);
v_tag_2238_ = 0;
struct lean_results_1 _res = {v___x_2237_, v_tag_2238_};
return _res;
}
}
else
{
lean_object* v___x_2239_; lean_object* v___y_2240_; uint8_t v___y_2241_; 
lean_dec(v_a_2218_);
v___x_2239_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2239_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_);
v___y_2240_ = _res.v0;
v___y_2241_ = _res.v1;
}
if (v___y_2241_ == 0)
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; uint8_t v_tag_2245_; 
lean_dec(v___y_2240_);
lean_inc(v_j_2221_);
v___x_2242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2242_, 0, v_j_2221_);
lean_ctor_set(v___x_2242_, 1, v_snd_2217_);
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v_fType_2220_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
v___x_2244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2243_);
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
else
{
uint8_t v_tag_2246_; 
lean_dec_ref(v_fType_2220_);
lean_dec(v_snd_2217_);
v_tag_2246_ = 1;
struct lean_results_1 _res = {v___y_2240_, v_tag_2246_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0___boxed(lean_object* v_snd_2247_, lean_object* v_a_2248_, lean_object* v_____r_2249_, lean_object* v_fType_2250_, lean_object* v_j_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0(v_snd_2247_, v_a_2248_, v_____r_2249_, v_fType_2250_, v_j_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec(v_j_2251_);
return v_res_2257_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg(lean_object* v_upperBound_2258_, lean_object* v_xs_2259_, lean_object* v_a_2260_, lean_object* v_b_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
lean_object* v___y_2268_; uint8_t v___x_2279_; 
v___x_2279_ = lean_nat_dec_lt(v_a_2260_, v_upperBound_2258_);
if (v___x_2279_ == 0)
{
uint8_t v_tag_2280_; 
lean_dec(v_a_2260_);
v_tag_2280_ = 0;
struct lean_results_1 _res = {v_b_2261_, v_tag_2280_};
return _res;
}
else
{
lean_object* v_snd_2281_; lean_object* v_fst_2282_; lean_object* v_fst_2283_; lean_object* v_snd_2284_; lean_object* v___y_2286_; uint8_t v___x_2292_; 
v_snd_2281_ = lean_ctor_get(v_b_2261_, 1);
lean_inc(v_snd_2281_);
v_fst_2282_ = lean_ctor_get(v_b_2261_, 0);
lean_inc(v_fst_2282_);
lean_dec_ref(v_b_2261_);
v_fst_2283_ = lean_ctor_get(v_snd_2281_, 0);
lean_inc(v_fst_2283_);
v_snd_2284_ = lean_ctor_get(v_snd_2281_, 1);
lean_inc(v_snd_2284_);
lean_dec(v_snd_2281_);
v___x_2292_ = l_Lean_Expr_isForall(v_fst_2282_);
if (v___x_2292_ == 0)
{
lean_object* v___x_2293_; uint8_t v_transparency_2294_; uint8_t v___x_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
v___x_2293_ = l_Lean_Meta_Context_config(v___y_2262_);
v_transparency_2294_ = lean_ctor_get_uint8(v___x_2293_, 9);
lean_dec_ref(v___x_2293_);
v___x_2295_ = 0;
v___x_2296_ = lean_expr_instantiate_rev_range(v_fst_2282_, v_fst_2283_, v_a_2260_, v_xs_2259_);
lean_dec(v_fst_2283_);
lean_dec(v_fst_2282_);
v___x_2297_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2294_, v___x_2295_);
if (v___x_2297_ == 0)
{
lean_object* v_keyedConfig_2298_; uint8_t v_trackZetaDelta_2299_; lean_object* v_zetaDeltaSet_2300_; lean_object* v_lctx_2301_; lean_object* v_localInstances_2302_; lean_object* v_defEqCtx_x3f_2303_; lean_object* v_synthPendingDepth_2304_; lean_object* v_customCanUnfoldPredicate_x3f_2305_; uint8_t v_univApprox_2306_; uint8_t v_inTypeClassResolution_2307_; uint8_t v_cacheInferType_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
v_keyedConfig_2298_ = lean_ctor_get(v___y_2262_, 0);
v_trackZetaDelta_2299_ = lean_ctor_get_uint8(v___y_2262_, sizeof(void*)*7);
v_zetaDeltaSet_2300_ = lean_ctor_get(v___y_2262_, 1);
v_lctx_2301_ = lean_ctor_get(v___y_2262_, 2);
v_localInstances_2302_ = lean_ctor_get(v___y_2262_, 3);
v_defEqCtx_x3f_2303_ = lean_ctor_get(v___y_2262_, 4);
v_synthPendingDepth_2304_ = lean_ctor_get(v___y_2262_, 5);
v_customCanUnfoldPredicate_x3f_2305_ = lean_ctor_get(v___y_2262_, 6);
v_univApprox_2306_ = lean_ctor_get_uint8(v___y_2262_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2307_ = lean_ctor_get_uint8(v___y_2262_, sizeof(void*)*7 + 2);
v_cacheInferType_2308_ = lean_ctor_get_uint8(v___y_2262_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2298_);
v___x_2309_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2295_, v_keyedConfig_2298_);
lean_inc(v_customCanUnfoldPredicate_x3f_2305_);
lean_inc(v_synthPendingDepth_2304_);
lean_inc(v_defEqCtx_x3f_2303_);
lean_inc_ref(v_localInstances_2302_);
lean_inc_ref(v_lctx_2301_);
lean_inc(v_zetaDeltaSet_2300_);
v___x_2310_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2310_, 0, v___x_2309_);
lean_ctor_set(v___x_2310_, 1, v_zetaDeltaSet_2300_);
lean_ctor_set(v___x_2310_, 2, v_lctx_2301_);
lean_ctor_set(v___x_2310_, 3, v_localInstances_2302_);
lean_ctor_set(v___x_2310_, 4, v_defEqCtx_x3f_2303_);
lean_ctor_set(v___x_2310_, 5, v_synthPendingDepth_2304_);
lean_ctor_set(v___x_2310_, 6, v_customCanUnfoldPredicate_x3f_2305_);
lean_ctor_set_uint8(v___x_2310_, sizeof(void*)*7, v_trackZetaDelta_2299_);
lean_ctor_set_uint8(v___x_2310_, sizeof(void*)*7 + 1, v_univApprox_2306_);
lean_ctor_set_uint8(v___x_2310_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2307_);
lean_ctor_set_uint8(v___x_2310_, sizeof(void*)*7 + 3, v_cacheInferType_2308_);
v___x_2311_ = lean_whnf(v___x_2296_, v___x_2310_, v___y_2263_, v___y_2264_, v___y_2265_);
lean_dec_ref_known(v___x_2310_, 7);
v___y_2286_ = v___x_2311_;
goto v___jp_2285_;
}
else
{
lean_object* v___x_2312_; 
v___x_2312_ = lean_whnf(v___x_2296_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
v___y_2286_ = v___x_2312_;
goto v___jp_2285_;
}
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = lean_box(0);
lean_inc(v_a_2260_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0(v_snd_2284_, v_a_2260_, v___x_2313_, v_fst_2282_, v_fst_2283_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
v___x_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2314_, 0, _res.v0);
}
lean_dec(v_fst_2283_);
v___y_2268_ = v___x_2314_;
goto v___jp_2267_;
}
v___jp_2285_:
{
if (lean_ptr_tag(v___y_2286_) == 0)
{
lean_object* v_a_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; 
v_a_2287_ = lean_ctor_get(v___y_2286_, 0);
lean_inc(v_a_2287_);
lean_dec_ref_known(v___y_2286_, 1);
v___x_2288_ = lean_box(0);
lean_inc(v_a_2260_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___lam__0(v_snd_2284_, v_a_2260_, v___x_2288_, v_a_2287_, v_a_2260_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
v___x_2289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2289_, 0, _res.v0);
}
v___y_2268_ = v___x_2289_;
goto v___jp_2267_;
}
else
{
lean_object* v_a_2290_; uint8_t v_tag_2291_; 
lean_dec(v_snd_2284_);
lean_dec(v_a_2260_);
v_a_2290_ = lean_ctor_get(v___y_2286_, 0);
lean_inc(v_a_2290_);
lean_dec_ref_known(v___y_2286_, 1);
v_tag_2291_ = 1;
struct lean_results_1 _res = {v_a_2290_, v_tag_2291_};
return _res;
}
}
}
v___jp_2267_:
{
if (lean_ptr_tag(v___y_2268_) == 0)
{
lean_object* v_a_2269_; 
v_a_2269_ = lean_ctor_get(v___y_2268_, 0);
lean_inc(v_a_2269_);
lean_dec_ref_known(v___y_2268_, 1);
if (lean_obj_tag(v_a_2269_) == 0)
{
lean_object* v_a_2270_; uint8_t v_tag_2271_; 
lean_dec(v_a_2260_);
v_a_2270_ = lean_ctor_get(v_a_2269_, 0);
lean_inc(v_a_2270_);
lean_dec_ref_known(v_a_2269_, 1);
v_tag_2271_ = 0;
struct lean_results_1 _res = {v_a_2270_, v_tag_2271_};
return _res;
}
else
{
lean_object* v_a_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v_a_2272_ = lean_ctor_get(v_a_2269_, 0);
lean_inc(v_a_2272_);
lean_dec_ref_known(v_a_2269_, 1);
v___x_2273_ = lean_unsigned_to_nat(1u);
v___x_2274_ = lean_nat_add(v_a_2260_, v___x_2273_);
lean_dec(v_a_2260_);
v_a_2260_ = v___x_2274_;
v_b_2261_ = v_a_2272_;
goto _start;
}
}
else
{
lean_object* v_a_2277_; uint8_t v_tag_2278_; 
lean_dec(v_a_2260_);
v_a_2277_ = lean_ctor_get(v___y_2268_, 0);
lean_inc(v_a_2277_);
lean_dec_ref_known(v___y_2268_, 1);
v_tag_2278_ = 1;
struct lean_results_1 _res = {v_a_2277_, v_tag_2278_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg___boxed(lean_object* v_upperBound_2315_, lean_object* v_xs_2316_, lean_object* v_a_2317_, lean_object* v_b_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
lean_object* v_res_2324_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg(v_upperBound_2315_, v_xs_2316_, v_a_2317_, v_b_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_);
v_res_2324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2324_, 0, _res.v0);
}
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec_ref(v_xs_2316_);
lean_dec(v_upperBound_2315_);
return v_res_2324_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3(void){
_start:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__2));
v___x_2332_ = l_Lean_stringToMessageData(v___x_2331_);
return v___x_2332_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5(void){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2334_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__4));
v___x_2335_ = l_Lean_stringToMessageData(v___x_2334_);
return v___x_2335_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6(void){
_start:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2336_ = lean_unsigned_to_nat(0u);
v___x_2337_ = lean_nat_to_int(v___x_2336_);
return v___x_2337_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7(void){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = lean_unsigned_to_nat(1u);
v___x_2339_ = lean_nat_to_int(v___x_2338_);
return v___x_2339_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9(void){
_start:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___x_2341_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__8));
v___x_2342_ = l_Lean_stringToMessageData(v___x_2341_);
return v___x_2342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs(lean_object* v_tacticName_2343_, uint8_t v_explicit_2344_, lean_object* v_f_2345_, lean_object* v_xs_2346_, lean_object* v_i_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v___y_2354_; lean_object* v_lower_2355_; lean_object* v_upper_2356_; lean_object* v___y_2362_; lean_object* v_lower_2363_; lean_object* v_upper_2364_; 
if (v_explicit_2344_ == 0)
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
v___x_2369_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_f_2345_);
v___x_2370_ = lean_infer_type(v_f_2345_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
if (lean_ptr_tag(v___x_2370_) == 0)
{
lean_object* v_a_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2437_; 
v_a_2371_ = lean_ctor_get(v___x_2370_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v___x_2370_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2373_ = v___x_2370_;
v_isShared_2374_ = v_isSharedCheck_2437_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_a_2371_);
lean_dec(v___x_2370_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2437_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
v___x_2375_ = lean_array_get_size(v_xs_2346_);
v___x_2376_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__1));
v___x_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2377_, 0, v_a_2371_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg(v___x_2375_, v_xs_2346_, v___x_2369_, v___x_2377_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_object* v_snd_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2434_; 
v_snd_2380_ = lean_ctor_get(v___y_2378_, 1);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___y_2378_);
if (v_isSharedCheck_2434_ == 0)
{
lean_object* v_unused_2435_; 
v_unused_2435_ = lean_ctor_get(v___y_2378_, 0);
lean_dec(v_unused_2435_);
v___x_2382_ = v___y_2378_;
v_isShared_2383_ = v_isSharedCheck_2434_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_snd_2380_);
lean_dec(v___y_2378_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2434_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v_snd_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2432_; 
v_snd_2384_ = lean_ctor_get(v_snd_2380_, 1);
v_isSharedCheck_2432_ = !lean_is_exclusive(v_snd_2380_);
if (v_isSharedCheck_2432_ == 0)
{
lean_object* v_unused_2433_; 
v_unused_2433_ = lean_ctor_get(v_snd_2380_, 0);
lean_dec(v_unused_2433_);
v___x_2386_ = v_snd_2380_;
v_isShared_2387_ = v_isSharedCheck_2432_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_snd_2384_);
lean_dec(v_snd_2380_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2432_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___y_2389_; lean_object* v___y_2397_; lean_object* v___x_2419_; lean_object* v___y_2421_; uint8_t v___x_2426_; 
v___x_2419_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6);
v___x_2426_ = lean_int_dec_lt(v___x_2419_, v_i_2347_);
if (v___x_2426_ == 0)
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2427_ = lean_array_get_size(v_snd_2384_);
v___x_2428_ = lean_nat_to_int(v___x_2427_);
v___x_2429_ = lean_int_add(v_i_2347_, v___x_2428_);
lean_dec(v___x_2428_);
v___y_2421_ = v___x_2429_;
goto v___jp_2420_;
}
else
{
lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2430_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7);
v___x_2431_ = lean_int_sub(v_i_2347_, v___x_2430_);
v___y_2421_ = v___x_2431_;
goto v___jp_2420_;
}
v___jp_2388_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; uint8_t v___x_2395_; 
v___x_2390_ = lean_nat_abs(v___y_2389_);
lean_dec(v___y_2389_);
v___x_2391_ = lean_array_get(v___x_2369_, v_snd_2384_, v___x_2390_);
lean_dec(v___x_2390_);
lean_dec(v_snd_2384_);
lean_inc(v___x_2391_);
lean_inc_ref(v_xs_2346_);
v___x_2392_ = l_Array_toSubarray___redArg(v_xs_2346_, v___x_2369_, v___x_2391_);
v___x_2393_ = l_Subarray_copy___redArg(v___x_2392_);
v___x_2394_ = l_Lean_mkAppN(v_f_2345_, v___x_2393_);
lean_dec_ref(v___x_2393_);
v___x_2395_ = lean_nat_dec_le(v___x_2391_, v___x_2369_);
if (v___x_2395_ == 0)
{
v___y_2362_ = v___x_2394_;
v_lower_2363_ = v___x_2391_;
v_upper_2364_ = v___x_2375_;
goto v___jp_2361_;
}
else
{
lean_dec(v___x_2391_);
v___y_2362_ = v___x_2394_;
v_lower_2363_ = v___x_2369_;
v_upper_2364_ = v___x_2375_;
goto v___jp_2361_;
}
}
v___jp_2396_:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2401_; 
lean_dec(v___y_2397_);
v___x_2398_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1);
v___x_2399_ = l_Lean_stringToMessageData(v_tacticName_2343_);
if (v_isShared_2387_ == 0)
{
lean_ctor_set_tag(v___x_2386_, 8);
lean_ctor_set(v___x_2386_, 1, v___x_2399_);
lean_ctor_set(v___x_2386_, 0, v___x_2398_);
v___x_2401_ = v___x_2386_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2398_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v___x_2399_);
v___x_2401_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2402_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3);
if (v_isShared_2383_ == 0)
{
lean_ctor_set_tag(v___x_2382_, 8);
lean_ctor_set(v___x_2382_, 1, v___x_2402_);
lean_ctor_set(v___x_2382_, 0, v___x_2401_);
v___x_2404_ = v___x_2382_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2401_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v___x_2402_);
v___x_2404_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
v___x_2405_ = lean_array_get_size(v_snd_2384_);
lean_dec(v_snd_2384_);
v___x_2406_ = l_Nat_reprFast(v___x_2405_);
if (v_isShared_2374_ == 0)
{
lean_ctor_set_tag(v___x_2373_, 3);
lean_ctor_set(v___x_2373_, 0, v___x_2406_);
v___x_2408_ = v___x_2373_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v___x_2406_);
v___x_2408_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___y_2413_; uint8_t v___y_2414_; uint8_t v_tag_2415_; 
v___x_2409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2408_);
v___x_2410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2404_);
lean_ctor_set(v___x_2410_, 1, v___x_2409_);
v___x_2411_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__5);
v___x_2412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
lean_ctor_set(v___x_2412_, 1, v___x_2411_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2412_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
v___y_2413_ = _res.v0;
v___y_2414_ = _res.v1;
}
v_tag_2415_ = 1;
struct lean_results_1 _res = {v___y_2413_, v_tag_2415_};
return _res;
}
}
}
}
v___jp_2420_:
{
uint8_t v___x_2422_; 
v___x_2422_ = lean_int_dec_lt(v___y_2421_, v___x_2419_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v___x_2424_; uint8_t v___x_2425_; 
v___x_2423_ = lean_array_get_size(v_snd_2384_);
v___x_2424_ = lean_nat_to_int(v___x_2423_);
v___x_2425_ = lean_int_dec_le(v___x_2424_, v___y_2421_);
lean_dec(v___x_2424_);
if (v___x_2425_ == 0)
{
lean_del_object(v___x_2386_);
lean_del_object(v___x_2382_);
lean_del_object(v___x_2373_);
lean_dec_ref(v_tacticName_2343_);
v___y_2389_ = v___y_2421_;
goto v___jp_2388_;
}
else
{
lean_dec_ref(v_xs_2346_);
lean_dec_ref(v_f_2345_);
v___y_2397_ = v___y_2421_;
goto v___jp_2396_;
}
}
else
{
lean_dec_ref(v_xs_2346_);
lean_dec_ref(v_f_2345_);
v___y_2397_ = v___y_2421_;
goto v___jp_2396_;
}
}
}
}
}
else
{
uint8_t v_tag_2436_; 
lean_del_object(v___x_2373_);
lean_dec_ref(v_xs_2346_);
lean_dec_ref(v_f_2345_);
lean_dec_ref(v_tacticName_2343_);
v_tag_2436_ = 1;
struct lean_results_1 _res = {v___y_2378_, v_tag_2436_};
return _res;
}
}
}
else
{
lean_object* v_a_2438_; uint8_t v_tag_2439_; 
lean_dec_ref(v_xs_2346_);
lean_dec_ref(v_f_2345_);
lean_dec_ref(v_tacticName_2343_);
v_a_2438_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_a_2438_);
lean_dec_ref_known(v___x_2370_, 1);
v_tag_2439_ = 1;
struct lean_results_1 _res = {v_a_2438_, v_tag_2439_};
return _res;
}
}
else
{
lean_object* v___x_2440_; lean_object* v___y_2442_; lean_object* v___y_2450_; lean_object* v___x_2466_; lean_object* v___y_2468_; uint8_t v___x_2473_; 
v___x_2440_ = lean_unsigned_to_nat(0u);
v___x_2466_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6);
v___x_2473_ = lean_int_dec_lt(v___x_2466_, v_i_2347_);
if (v___x_2473_ == 0)
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2474_ = lean_array_get_size(v_xs_2346_);
v___x_2475_ = lean_nat_to_int(v___x_2474_);
v___x_2476_ = lean_int_add(v_i_2347_, v___x_2475_);
lean_dec(v___x_2475_);
v___y_2468_ = v___x_2476_;
goto v___jp_2467_;
}
else
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2477_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7);
v___x_2478_ = lean_int_sub(v_i_2347_, v___x_2477_);
v___y_2468_ = v___x_2478_;
goto v___jp_2467_;
}
v___jp_2441_:
{
lean_object* v_idx_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; uint8_t v___x_2448_; 
v_idx_2443_ = lean_nat_abs(v___y_2442_);
lean_dec(v___y_2442_);
lean_inc(v_idx_2443_);
lean_inc_ref(v_xs_2346_);
v___x_2444_ = l_Array_toSubarray___redArg(v_xs_2346_, v___x_2440_, v_idx_2443_);
v___x_2445_ = l_Subarray_copy___redArg(v___x_2444_);
v___x_2446_ = l_Lean_mkAppN(v_f_2345_, v___x_2445_);
lean_dec_ref(v___x_2445_);
v___x_2447_ = lean_array_get_size(v_xs_2346_);
v___x_2448_ = lean_nat_dec_le(v_idx_2443_, v___x_2440_);
if (v___x_2448_ == 0)
{
v___y_2354_ = v___x_2446_;
v_lower_2355_ = v_idx_2443_;
v_upper_2356_ = v___x_2447_;
goto v___jp_2353_;
}
else
{
lean_dec(v_idx_2443_);
v___y_2354_ = v___x_2446_;
v_lower_2355_ = v___x_2440_;
v_upper_2356_ = v___x_2447_;
goto v___jp_2353_;
}
}
v___jp_2449_:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; uint8_t v_tag_2465_; 
lean_dec(v___y_2450_);
v___x_2451_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1);
v___x_2452_ = l_Lean_stringToMessageData(v_tacticName_2343_);
v___x_2453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2451_);
lean_ctor_set(v___x_2453_, 1, v___x_2452_);
v___x_2454_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__3);
v___x_2455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___x_2453_);
lean_ctor_set(v___x_2455_, 1, v___x_2454_);
v___x_2456_ = lean_array_get_size(v_xs_2346_);
lean_dec_ref(v_xs_2346_);
v___x_2457_ = l_Nat_reprFast(v___x_2456_);
v___x_2458_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2457_);
v___x_2459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2459_, 0, v___x_2458_);
v___x_2460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2455_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
v___x_2461_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__9);
v___x_2462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2460_);
lean_ctor_set(v___x_2462_, 1, v___x_2461_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2462_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
v_tag_2465_ = 1;
struct lean_results_1 _res = {v___y_2463_, v_tag_2465_};
return _res;
}
v___jp_2467_:
{
uint8_t v___x_2469_; 
v___x_2469_ = lean_int_dec_lt(v___y_2468_, v___x_2466_);
if (v___x_2469_ == 0)
{
lean_object* v___x_2470_; lean_object* v___x_2471_; uint8_t v___x_2472_; 
v___x_2470_ = lean_array_get_size(v_xs_2346_);
v___x_2471_ = lean_nat_to_int(v___x_2470_);
v___x_2472_ = lean_int_dec_le(v___x_2471_, v___y_2468_);
lean_dec(v___x_2471_);
if (v___x_2472_ == 0)
{
lean_dec_ref(v_tacticName_2343_);
v___y_2442_ = v___y_2468_;
goto v___jp_2441_;
}
else
{
lean_dec_ref(v_f_2345_);
v___y_2450_ = v___y_2468_;
goto v___jp_2449_;
}
}
else
{
lean_dec_ref(v_f_2345_);
v___y_2450_ = v___y_2468_;
goto v___jp_2449_;
}
}
}
v___jp_2353_:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v_tag_2360_; 
v___x_2357_ = l_Array_toSubarray___redArg(v_xs_2346_, v_lower_2355_, v_upper_2356_);
v___x_2358_ = l_Subarray_copy___redArg(v___x_2357_);
v___x_2359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___y_2354_);
lean_ctor_set(v___x_2359_, 1, v___x_2358_);
v_tag_2360_ = 0;
struct lean_results_1 _res = {v___x_2359_, v_tag_2360_};
return _res;
}
v___jp_2361_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; uint8_t v_tag_2368_; 
v___x_2365_ = l_Array_toSubarray___redArg(v_xs_2346_, v_lower_2363_, v_upper_2364_);
v___x_2366_ = l_Subarray_copy___redArg(v___x_2365_);
v___x_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2367_, 0, v___y_2362_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
v_tag_2368_ = 0;
struct lean_results_1 _res = {v___x_2367_, v_tag_2368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___boxed(lean_object* v_tacticName_2479_, lean_object* v_explicit_2480_, lean_object* v_f_2481_, lean_object* v_xs_2482_, lean_object* v_i_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_){
_start:
{
uint8_t v_explicit_boxed_2489_; lean_object* v_res_2490_; 
v_explicit_boxed_2489_ = lean_unbox(v_explicit_2480_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs(v_tacticName_2479_, v_explicit_boxed_2489_, v_f_2481_, v_xs_2482_, v_i_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_);
v_res_2490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2490_, 0, _res.v0);
}
lean_dec(v_a_2487_);
lean_dec_ref(v_a_2486_);
lean_dec(v_a_2485_);
lean_dec_ref(v_a_2484_);
lean_dec(v_i_2483_);
return v_res_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1(lean_object* v_upperBound_2491_, lean_object* v_xs_2492_, lean_object* v_inst_2493_, lean_object* v_R_2494_, lean_object* v_a_2495_, lean_object* v_b_2496_, lean_object* v_c_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___redArg(v_upperBound_2491_, v_xs_2492_, v_a_2495_, v_b_2496_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1___boxed(lean_object* v_upperBound_2505_, lean_object* v_xs_2506_, lean_object* v_inst_2507_, lean_object* v_R_2508_, lean_object* v_a_2509_, lean_object* v_b_2510_, lean_object* v_c_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
lean_object* v_res_2517_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs_spec__1(v_upperBound_2505_, v_xs_2506_, v_inst_2507_, v_R_2508_, v_a_2509_, v_b_2510_, v_c_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
v_res_2517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2517_, 0, _res.v0);
}
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec_ref(v_xs_2506_);
lean_dec(v_upperBound_2505_);
return v_res_2517_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2518_ = lean_unsigned_to_nat(2u);
v___x_2519_ = lean_nat_to_int(v___x_2518_);
return v___x_2519_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; 
v___x_2520_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0);
v___x_2521_ = lean_int_neg(v___x_2520_);
return v___x_2521_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__2));
v___x_2524_ = l_Lean_stringToMessageData(v___x_2523_);
return v___x_2524_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2526_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__4));
v___x_2527_ = l_Lean_stringToMessageData(v___x_2526_);
return v___x_2527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgN___lam__0(lean_object* v_mvarId_2528_, lean_object* v_tacticName_2529_, uint8_t v_explicit_2530_, lean_object* v_i_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_){
_start:
{
lean_object* v___y_2537_; uint8_t v___y_2538_; 
lean_inc(v_mvarId_2528_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhsRhsCore(v_mvarId_2528_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
if (v___y_2538_ == 0)
{
lean_object* v_fst_2539_; lean_object* v_snd_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2620_; 
v_fst_2539_ = lean_ctor_get(v___y_2537_, 0);
v_snd_2540_ = lean_ctor_get(v___y_2537_, 1);
v_isSharedCheck_2620_ = !lean_is_exclusive(v___y_2537_);
if (v_isSharedCheck_2620_ == 0)
{
v___x_2542_ = v___y_2537_;
v_isShared_2543_ = v_isSharedCheck_2620_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_snd_2540_);
lean_inc(v_fst_2539_);
lean_dec(v___y_2537_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2620_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v___y_2544_; uint8_t v___y_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_fst_2539_, v___y_2533_);
v___y_2544_ = _res.v0;
v___y_2545_ = _res.v1;
}
v___x_2546_ = l_Lean_Expr_cleanupAnnotations(v___y_2544_);
lean_dec(v___y_2544_);
v___x_2547_ = l_Lean_Expr_isForall(v___x_2546_);
if (v___x_2547_ == 0)
{
uint8_t v___x_2572_; 
lean_del_object(v___x_2542_);
v___x_2572_ = l_Lean_Expr_isApp(v___x_2546_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
lean_dec(v_snd_2540_);
lean_dec(v_mvarId_2528_);
v___x_2573_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1);
v___x_2574_ = l_Lean_stringToMessageData(v_tacticName_2529_);
v___x_2575_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___x_2573_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__5);
v___x_2577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2575_);
lean_ctor_set(v___x_2577_, 1, v___x_2576_);
v___x_2578_ = l_Lean_indentExpr(v___x_2546_);
v___x_2579_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2577_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2579_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
}
else
{
lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v___x_2582_ = l_Lean_Expr_getAppFn(v___x_2546_);
v___x_2583_ = l_Lean_Expr_getAppNumArgs(v___x_2546_);
v___x_2584_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2583_, v___x_2546_);
lean_dec_ref(v___x_2546_);
lean_dec(v___x_2583_);
lean_inc_ref(v_tacticName_2529_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs(v_tacticName_2529_, v_explicit_2530_, v___x_2582_, v___x_2584_, v_i_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v_fst_2587_; lean_object* v_snd_2588_; lean_object* v___y_2589_; uint8_t v___y_2590_; 
v_fst_2587_ = lean_ctor_get(v___y_2585_, 0);
lean_inc(v_fst_2587_);
v_snd_2588_ = lean_ctor_get(v___y_2585_, 1);
lean_inc(v_snd_2588_);
lean_dec(v___y_2585_);
lean_inc(v_mvarId_2528_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2528_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2589_ = _res.v0;
v___y_2590_ = _res.v1;
}
if (v___y_2590_ == 0)
{
lean_object* v___y_2591_; uint8_t v___y_2592_; 
lean_inc_ref(v_tacticName_2529_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_mkCongrArgZeroThm(v_tacticName_2529_, v___y_2589_, v_fst_2587_, v_snd_2588_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v_snd_2593_; lean_object* v_fst_2594_; lean_object* v_fst_2595_; lean_object* v_snd_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2610_; 
v_snd_2593_ = lean_ctor_get(v___y_2591_, 1);
lean_inc(v_snd_2593_);
v_fst_2594_ = lean_ctor_get(v___y_2591_, 0);
lean_inc(v_fst_2594_);
lean_dec(v___y_2591_);
v_fst_2595_ = lean_ctor_get(v_snd_2593_, 0);
v_snd_2596_ = lean_ctor_get(v_snd_2593_, 1);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_snd_2593_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2598_ = v_snd_2593_;
v_isShared_2599_ = v_isSharedCheck_2610_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_snd_2596_);
lean_inc(v_fst_2595_);
lean_dec(v_snd_2593_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2610_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___y_2600_; uint8_t v___y_2601_; 
lean_inc(v_fst_2594_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhsFromProof(v_tacticName_2529_, v_snd_2540_, v_fst_2594_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2600_ = _res.v0;
v___y_2601_ = _res.v1;
}
if (v___y_2601_ == 0)
{
lean_object* v___y_2602_; uint8_t v___y_2603_; lean_object* v___x_2604_; lean_object* v___x_2606_; 
lean_dec(v___y_2600_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_2528_, v_fst_2594_, v___y_2533_);
v___y_2602_ = _res.v0;
v___y_2603_ = _res.v1;
}
lean_dec(v___y_2602_);
v___x_2604_ = lean_array_to_list(v_snd_2596_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set_tag(v___x_2598_, 1);
lean_ctor_set(v___x_2598_, 1, v___x_2604_);
v___x_2606_ = v___x_2598_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v_fst_2595_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
uint8_t v_tag_2607_; 
v_tag_2607_ = 0;
struct lean_results_1 _res = {v___x_2606_, v_tag_2607_};
return _res;
}
}
else
{
uint8_t v_tag_2609_; 
lean_del_object(v___x_2598_);
lean_dec(v_snd_2596_);
lean_dec(v_fst_2595_);
lean_dec(v_fst_2594_);
lean_dec(v_mvarId_2528_);
v_tag_2609_ = 1;
struct lean_results_1 _res = {v___y_2600_, v_tag_2609_};
return _res;
}
}
}
else
{
uint8_t v_tag_2611_; 
lean_dec(v_snd_2540_);
lean_dec_ref(v_tacticName_2529_);
lean_dec(v_mvarId_2528_);
v_tag_2611_ = 1;
struct lean_results_1 _res = {v___y_2591_, v_tag_2611_};
return _res;
}
}
else
{
uint8_t v_tag_2612_; 
lean_dec(v_snd_2588_);
lean_dec(v_fst_2587_);
lean_dec(v_snd_2540_);
lean_dec_ref(v_tacticName_2529_);
lean_dec(v_mvarId_2528_);
v_tag_2612_ = 1;
struct lean_results_1 _res = {v___y_2589_, v_tag_2612_};
return _res;
}
}
else
{
uint8_t v_tag_2613_; 
lean_dec(v_snd_2540_);
lean_dec_ref(v_tacticName_2529_);
lean_dec(v_mvarId_2528_);
v_tag_2613_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2613_};
return _res;
}
}
}
else
{
lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v___x_2614_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__0);
v___x_2615_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1);
v___x_2616_ = lean_int_dec_lt(v_i_2531_, v___x_2615_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2617_; uint8_t v___x_2618_; 
v___x_2617_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6);
v___x_2618_ = lean_int_dec_eq(v_i_2531_, v___x_2617_);
if (v___x_2618_ == 0)
{
uint8_t v___x_2619_; 
v___x_2619_ = lean_int_dec_lt(v___x_2614_, v_i_2531_);
if (v___x_2619_ == 0)
{
lean_del_object(v___x_2542_);
v___y_2549_ = v___y_2532_;
v___y_2550_ = v___y_2533_;
v___y_2551_ = v___y_2534_;
v___y_2552_ = v___y_2535_;
goto v___jp_2548_;
}
else
{
lean_dec_ref(v___x_2546_);
lean_dec(v_snd_2540_);
lean_dec(v_mvarId_2528_);
goto v___jp_2561_;
}
}
else
{
lean_dec_ref(v___x_2546_);
lean_dec(v_snd_2540_);
lean_dec(v_mvarId_2528_);
goto v___jp_2561_;
}
}
else
{
lean_dec_ref(v___x_2546_);
lean_dec(v_snd_2540_);
lean_dec(v_mvarId_2528_);
goto v___jp_2561_;
}
}
v___jp_2548_:
{
lean_object* v___x_2553_; uint8_t v___x_2554_; 
v___x_2553_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7);
v___x_2554_ = lean_int_dec_eq(v_i_2531_, v___x_2553_);
if (v___x_2554_ == 0)
{
lean_object* v___x_2555_; uint8_t v___x_2556_; 
v___x_2555_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1);
v___x_2556_ = lean_int_dec_eq(v_i_2531_, v___x_2555_);
return l_Lean_Elab_Tactic_Conv_congrArgForall(v_tacticName_2529_, v___x_2556_, v_mvarId_2528_, v___x_2546_, v_snd_2540_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_);
}
else
{
return l_Lean_Elab_Tactic_Conv_congrArgForall(v_tacticName_2529_, v___x_2547_, v_mvarId_2528_, v___x_2546_, v_snd_2540_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_);
}
}
v___jp_2561_:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2565_; 
v___x_2562_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs___closed__1);
v___x_2563_ = l_Lean_stringToMessageData(v_tacticName_2529_);
if (v_isShared_2543_ == 0)
{
lean_ctor_set_tag(v___x_2542_, 8);
lean_ctor_set(v___x_2542_, 1, v___x_2563_);
lean_ctor_set(v___x_2542_, 0, v___x_2562_);
v___x_2565_ = v___x_2542_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2571_, 1, v___x_2563_);
v___x_2565_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___y_2568_; uint8_t v___y_2569_; uint8_t v_tag_2570_; 
v___x_2566_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__3);
v___x_2567_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2565_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_2567_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v___y_2568_ = _res.v0;
v___y_2569_ = _res.v1;
}
v_tag_2570_ = 1;
struct lean_results_1 _res = {v___y_2568_, v_tag_2570_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2621_; 
lean_dec_ref(v_tacticName_2529_);
lean_dec(v_mvarId_2528_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v___y_2537_, v_tag_2621_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___boxed(lean_object* v_mvarId_2622_, lean_object* v_tacticName_2623_, lean_object* v_explicit_2624_, lean_object* v_i_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
uint8_t v_explicit_boxed_2631_; lean_object* v_res_2632_; 
v_explicit_boxed_2631_ = lean_unbox(v_explicit_2624_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrArgN___lam__0(v_mvarId_2622_, v_tacticName_2623_, v_explicit_boxed_2631_, v_i_2625_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
v_res_2632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2632_, 0, _res.v0);
}
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v_i_2625_);
return v_res_2632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_congrArgN(lean_object* v_tacticName_2633_, lean_object* v_mvarId_2634_, lean_object* v_i_2635_, uint8_t v_explicit_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_){
_start:
{
lean_object* v___x_2642_; lean_object* v___f_2643_; 
v___x_2642_ = lean_box(v_explicit_2636_);
lean_inc(v_mvarId_2634_);
v___f_2643_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2643_, 0, v_mvarId_2634_);
lean_closure_set(v___f_2643_, 1, v_tacticName_2633_);
lean_closure_set(v___f_2643_, 2, v___x_2642_);
lean_closure_set(v___f_2643_, 3, v_i_2635_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_2634_, v___f_2643_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_congrArgN___boxed(lean_object* v_tacticName_2646_, lean_object* v_mvarId_2647_, lean_object* v_i_2648_, lean_object* v_explicit_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_){
_start:
{
uint8_t v_explicit_boxed_2655_; lean_object* v_res_2656_; 
v_explicit_boxed_2655_ = lean_unbox(v_explicit_2649_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrArgN(v_tacticName_2646_, v_mvarId_2647_, v_i_2648_, v_explicit_boxed_2655_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_);
v_res_2656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2656_, 0, _res.v0);
}
lean_dec(v_a_2653_);
lean_dec_ref(v_a_2652_);
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
return v_res_2656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalArg___redArg(lean_object* v_tacticName_2657_, lean_object* v_i_2658_, uint8_t v_explicit_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_){
_start:
{
lean_object* v___x_2666_; uint8_t v___x_2667_; 
v___x_2666_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__6);
v___x_2667_ = lean_int_dec_eq(v_i_2658_, v___x_2666_);
if (v___x_2667_ == 0)
{
lean_object* v___y_2668_; uint8_t v___y_2669_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
v___y_2668_ = _res.v0;
v___y_2669_ = _res.v1;
}
if (v___y_2669_ == 0)
{
lean_object* v___y_2670_; uint8_t v___y_2671_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrArgN(v_tacticName_2657_, v___y_2668_, v_i_2658_, v_explicit_2659_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
v___y_2670_ = _res.v0;
v___y_2671_ = _res.v1;
}
if (v___y_2671_ == 0)
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___y_2670_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
}
else
{
uint8_t v_tag_2674_; 
v_tag_2674_ = 1;
struct lean_results_1 _res = {v___y_2670_, v_tag_2674_};
return _res;
}
}
else
{
uint8_t v_tag_2675_; 
lean_dec(v_i_2658_);
lean_dec_ref(v_tacticName_2657_);
v_tag_2675_ = 1;
struct lean_results_1 _res = {v___y_2668_, v_tag_2675_};
return _res;
}
}
else
{
lean_object* v___y_2676_; uint8_t v___y_2677_; 
lean_dec(v_i_2658_);
lean_dec_ref(v_tacticName_2657_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
v___y_2676_ = _res.v0;
v___y_2677_ = _res.v1;
}
if (v___y_2677_ == 0)
{
lean_object* v___y_2678_; uint8_t v___y_2679_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_congrFunN(v___y_2676_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2680_ = lean_box(0);
v___x_2681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2681_, 0, v___y_2678_);
lean_ctor_set(v___x_2681_, 1, v___x_2680_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2681_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
}
else
{
uint8_t v_tag_2684_; 
v_tag_2684_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2684_};
return _res;
}
}
else
{
uint8_t v_tag_2685_; 
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2676_, v_tag_2685_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalArg___redArg___boxed(lean_object* v_tacticName_2686_, lean_object* v_i_2687_, lean_object* v_explicit_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_){
_start:
{
uint8_t v_explicit_boxed_2695_; lean_object* v_res_2696_; 
v_explicit_boxed_2695_ = lean_unbox(v_explicit_2688_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalArg___redArg(v_tacticName_2686_, v_i_2687_, v_explicit_boxed_2695_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_, v_a_2693_);
v_res_2696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2696_, 0, _res.v0);
}
lean_dec(v_a_2693_);
lean_dec_ref(v_a_2692_);
lean_dec(v_a_2691_);
lean_dec_ref(v_a_2690_);
lean_dec(v_a_2689_);
return v_res_2696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalArg(lean_object* v_tacticName_2697_, lean_object* v_i_2698_, uint8_t v_explicit_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalArg___redArg(v_tacticName_2697_, v_i_2698_, v_explicit_2699_, v_a_2701_, v_a_2704_, v_a_2705_, v_a_2706_, v_a_2707_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalArg___boxed(lean_object* v_tacticName_2711_, lean_object* v_i_2712_, lean_object* v_explicit_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_){
_start:
{
uint8_t v_explicit_boxed_2723_; lean_object* v_res_2724_; 
v_explicit_boxed_2723_ = lean_unbox(v_explicit_2713_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalArg(v_tacticName_2711_, v_i_2712_, v_explicit_boxed_2723_, v_a_2714_, v_a_2715_, v_a_2716_, v_a_2717_, v_a_2718_, v_a_2719_, v_a_2720_, v_a_2721_);
v_res_2724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2724_, 0, _res.v0);
}
lean_dec(v_a_2721_);
lean_dec_ref(v_a_2720_);
lean_dec(v_a_2719_);
lean_dec_ref(v_a_2718_);
lean_dec(v_a_2717_);
lean_dec_ref(v_a_2716_);
lean_dec(v_a_2715_);
lean_dec_ref(v_a_2714_);
return v_res_2724_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2725_ = lean_box(0);
v___x_2726_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_2727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2727_, 0, v___x_2726_);
lean_ctor_set(v___x_2727_, 1, v___x_2725_);
return v___x_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg(){
_start:
{
lean_object* v___x_2729_; uint8_t v_tag_2730_; 
v___x_2729_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___closed__0);
v_tag_2730_ = 1;
struct lean_results_1 _res = {v___x_2729_, v_tag_2730_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg___boxed(lean_object* v___y_2731_){
_start:
{
lean_object* v_res_2732_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
v_res_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2732_, 0, _res.v0);
}
return v_res_2732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0(lean_object* v_00_u03b1_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___boxed(lean_object* v_00_u03b1_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_){
_start:
{
lean_object* v_res_2755_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0(v_00_u03b1_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_);
v_res_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2755_, 0, _res.v0);
}
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
lean_dec(v___y_2751_);
lean_dec_ref(v___y_2750_);
lean_dec(v___y_2749_);
lean_dec_ref(v___y_2748_);
lean_dec(v___y_2747_);
lean_dec_ref(v___y_2746_);
return v_res_2755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_elabArg(lean_object* v_stx_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_){
_start:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; uint8_t v___x_2785_; 
v___x_2783_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__0));
v___x_2784_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__1));
lean_inc(v_stx_2773_);
v___x_2785_ = l_Lean_Syntax_isOfKind(v_stx_2773_, v___x_2784_);
if (v___x_2785_ == 0)
{
lean_dec(v_stx_2773_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
else
{
lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; uint8_t v___x_2791_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2806_; lean_object* v_neg_x3f_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; 
v___x_2788_ = lean_unsigned_to_nat(1u);
v___x_2789_ = l_Lean_Syntax_getArg(v_stx_2773_, v___x_2788_);
lean_dec(v_stx_2773_);
v___x_2790_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__3));
lean_inc(v___x_2789_);
v___x_2791_ = l_Lean_Syntax_isOfKind(v___x_2789_, v___x_2790_);
if (v___x_2791_ == 0)
{
lean_dec(v___x_2789_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
else
{
lean_object* v___x_2829_; lean_object* v_tk_x3f_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___x_2848_; uint8_t v___x_2849_; 
v___x_2829_ = lean_unsigned_to_nat(0u);
v___x_2848_ = l_Lean_Syntax_getArg(v___x_2789_, v___x_2829_);
v___x_2849_ = l_Lean_Syntax_isNone(v___x_2848_);
if (v___x_2849_ == 0)
{
uint8_t v___x_2850_; 
lean_inc(v___x_2848_);
v___x_2850_ = l_Lean_Syntax_matchesNull(v___x_2848_, v___x_2788_);
if (v___x_2850_ == 0)
{
lean_dec(v___x_2848_);
lean_dec(v___x_2789_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
else
{
lean_object* v_tk_x3f_2853_; lean_object* v___x_2854_; 
v_tk_x3f_2853_ = l_Lean_Syntax_getArg(v___x_2848_, v___x_2829_);
lean_dec(v___x_2848_);
v___x_2854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2854_, 0, v_tk_x3f_2853_);
v_tk_x3f_2831_ = v___x_2854_;
v___y_2832_ = v_a_2774_;
v___y_2833_ = v_a_2775_;
v___y_2834_ = v_a_2776_;
v___y_2835_ = v_a_2777_;
v___y_2836_ = v_a_2778_;
v___y_2837_ = v_a_2779_;
v___y_2838_ = v_a_2780_;
v___y_2839_ = v_a_2781_;
goto v___jp_2830_;
}
}
else
{
lean_object* v___x_2855_; 
lean_dec(v___x_2848_);
v___x_2855_ = lean_box(0);
v_tk_x3f_2831_ = v___x_2855_;
v___y_2832_ = v_a_2774_;
v___y_2833_ = v_a_2775_;
v___y_2834_ = v_a_2776_;
v___y_2835_ = v_a_2777_;
v___y_2836_ = v_a_2778_;
v___y_2837_ = v_a_2779_;
v___y_2838_ = v_a_2780_;
v___y_2839_ = v_a_2781_;
goto v___jp_2830_;
}
v___jp_2830_:
{
lean_object* v___x_2840_; uint8_t v___x_2841_; 
v___x_2840_ = l_Lean_Syntax_getArg(v___x_2789_, v___x_2788_);
v___x_2841_ = l_Lean_Syntax_isNone(v___x_2840_);
if (v___x_2841_ == 0)
{
uint8_t v___x_2842_; 
lean_inc(v___x_2840_);
v___x_2842_ = l_Lean_Syntax_matchesNull(v___x_2840_, v___x_2788_);
if (v___x_2842_ == 0)
{
lean_dec(v___x_2840_);
lean_dec(v_tk_x3f_2831_);
lean_dec(v___x_2789_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
else
{
lean_object* v_neg_x3f_2845_; lean_object* v___x_2846_; 
v_neg_x3f_2845_ = l_Lean_Syntax_getArg(v___x_2840_, v___x_2829_);
lean_dec(v___x_2840_);
v___x_2846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2846_, 0, v_neg_x3f_2845_);
v___y_2806_ = v_tk_x3f_2831_;
v_neg_x3f_2807_ = v___x_2846_;
v___y_2808_ = v___y_2832_;
v___y_2809_ = v___y_2833_;
v___y_2810_ = v___y_2834_;
v___y_2811_ = v___y_2835_;
v___y_2812_ = v___y_2836_;
v___y_2813_ = v___y_2837_;
v___y_2814_ = v___y_2838_;
v___y_2815_ = v___y_2839_;
goto v___jp_2805_;
}
}
else
{
lean_object* v___x_2847_; 
lean_dec(v___x_2840_);
v___x_2847_ = lean_box(0);
v___y_2806_ = v_tk_x3f_2831_;
v_neg_x3f_2807_ = v___x_2847_;
v___y_2808_ = v___y_2832_;
v___y_2809_ = v___y_2833_;
v___y_2810_ = v___y_2834_;
v___y_2811_ = v___y_2835_;
v___y_2812_ = v___y_2836_;
v___y_2813_ = v___y_2837_;
v___y_2814_ = v___y_2838_;
v___y_2815_ = v___y_2839_;
goto v___jp_2805_;
}
}
}
v___jp_2792_:
{
if (!lean_is_scalar(v___y_2796_))
{
lean_dec_ref_known(v___y_2796_, 1);
return l_Lean_Elab_Tactic_Conv_evalArg___redArg(v___x_2783_, v___y_2799_, v___x_2791_, v___y_2797_, v___y_2794_, v___y_2793_, v___y_2795_, v___y_2798_);
}
else
{
uint8_t v___x_2800_; 
v___x_2800_ = 0;
return l_Lean_Elab_Tactic_Conv_evalArg___redArg(v___x_2783_, v___y_2799_, v___x_2800_, v___y_2797_, v___y_2794_, v___y_2793_, v___y_2795_, v___y_2798_);
}
}
v___jp_2805_:
{
lean_object* v___x_2816_; lean_object* v_i_2817_; lean_object* v___x_2818_; uint8_t v___x_2819_; 
v___x_2816_ = lean_unsigned_to_nat(2u);
v_i_2817_ = l_Lean_Syntax_getArg(v___x_2789_, v___x_2816_);
lean_dec(v___x_2789_);
v___x_2818_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__5));
lean_inc(v_i_2817_);
v___x_2819_ = l_Lean_Syntax_isOfKind(v_i_2817_, v___x_2818_);
if (v___x_2819_ == 0)
{
lean_dec(v_i_2817_);
lean_dec(v_neg_x3f_2807_);
lean_dec(v___y_2806_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_elabArg_spec__0___redArg();
}
else
{
if (!lean_is_scalar(v_neg_x3f_2807_))
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
lean_dec_ref_known(v_neg_x3f_2807_, 1);
v___x_2824_ = l_Lean_TSyntax_getNat(v_i_2817_);
lean_dec(v_i_2817_);
v___x_2825_ = lean_nat_to_int(v___x_2824_);
v___x_2826_ = lean_int_neg(v___x_2825_);
lean_dec(v___x_2825_);
v___y_2793_ = v___y_2813_;
v___y_2794_ = v___y_2812_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2806_;
v___y_2797_ = v___y_2809_;
v___y_2798_ = v___y_2815_;
v___y_2799_ = v___x_2826_;
goto v___jp_2792_;
}
else
{
lean_object* v___x_2822_; lean_object* v___x_2823_; 
v___x_2822_ = l_Lean_TSyntax_getNat(v_i_2817_);
lean_dec(v_i_2817_);
v___x_2823_ = lean_nat_to_int(v___x_2822_);
v___y_2793_ = v___y_2813_;
v___y_2794_ = v___y_2812_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2806_;
v___y_2797_ = v___y_2809_;
v___y_2798_ = v___y_2815_;
v___y_2799_ = v___x_2823_;
goto v___jp_2792_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_elabArg___boxed(lean_object* v_stx_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_){
_start:
{
lean_object* v_res_2866_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_elabArg(v_stx_2856_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_);
v_res_2866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2866_, 0, _res.v0);
}
lean_dec(v_a_2864_);
lean_dec_ref(v_a_2863_);
lean_dec(v_a_2862_);
lean_dec_ref(v_a_2861_);
lean_dec(v_a_2860_);
lean_dec_ref(v_a_2859_);
lean_dec(v_a_2858_);
lean_dec_ref(v_a_2857_);
return v_res_2866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1(){
_start:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2875_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2876_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__1));
v___x_2877_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___closed__1));
v___x_2878_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_elabArg___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2875_, v___x_2876_, v___x_2877_, v___x_2878_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___boxed(lean_object* v_a_2881_){
_start:
{
lean_object* v_res_2882_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1();
v_res_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2882_, 0, _res.v0);
}
return v_res_2882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalLhs___redArg(lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_){
_start:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2890_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalLhs___redArg___closed__0));
v___x_2891_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1, &l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_congrArgN___lam__0___closed__1);
v___x_2892_ = 0;
return l_Lean_Elab_Tactic_Conv_evalArg___redArg(v___x_2890_, v___x_2891_, v___x_2892_, v_a_2884_, v_a_2885_, v_a_2886_, v_a_2887_, v_a_2888_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalLhs___redArg___boxed(lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_res_2901_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalLhs___redArg(v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v_res_2901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2901_, 0, _res.v0);
}
lean_dec(v_a_2899_);
lean_dec_ref(v_a_2898_);
lean_dec(v_a_2897_);
lean_dec_ref(v_a_2896_);
lean_dec(v_a_2895_);
return v_res_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalLhs(lean_object* v_x_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalLhs___redArg(v_a_2904_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalLhs___boxed(lean_object* v_x_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_){
_start:
{
lean_object* v_res_2924_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalLhs(v_x_2914_, v_a_2915_, v_a_2916_, v_a_2917_, v_a_2918_, v_a_2919_, v_a_2920_, v_a_2921_, v_a_2922_);
v_res_2924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2924_, 0, _res.v0);
}
lean_dec(v_a_2922_);
lean_dec_ref(v_a_2921_);
lean_dec(v_a_2920_);
lean_dec_ref(v_a_2919_);
lean_dec(v_a_2918_);
lean_dec_ref(v_a_2917_);
lean_dec(v_a_2916_);
lean_dec_ref(v_a_2915_);
lean_dec(v_x_2914_);
return v_res_2924_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1(){
_start:
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2939_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2940_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__0));
v___x_2941_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2));
v___x_2942_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalLhs___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2939_, v___x_2940_, v___x_2941_, v___x_2942_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___boxed(lean_object* v_a_2945_){
_start:
{
lean_object* v_res_2946_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1();
v_res_2946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2946_, 0, _res.v0);
}
return v_res_2946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3(){
_start:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2973_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___closed__2));
v___x_2974_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_2973_, v___x_2974_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___boxed(lean_object* v_a_2977_){
_start:
{
lean_object* v_res_2978_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3();
v_res_2978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2978_, 0, _res.v0);
}
return v_res_2978_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1(void){
_start:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; 
v___x_2980_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrArgN_applyArgs___closed__7);
v___x_2981_ = lean_int_neg(v___x_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalRhs___redArg(lean_object* v_a_2982_, lean_object* v_a_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_){
_start:
{
lean_object* v___x_2988_; lean_object* v___x_2989_; uint8_t v___x_2990_; 
v___x_2988_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__0));
v___x_2989_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1, &l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_evalRhs___redArg___closed__1);
v___x_2990_ = 0;
return l_Lean_Elab_Tactic_Conv_evalArg___redArg(v___x_2988_, v___x_2989_, v___x_2990_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_, v_a_2986_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___redArg___boxed(lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_){
_start:
{
lean_object* v_res_2999_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalRhs___redArg(v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_, v_a_2997_);
v_res_2999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2999_, 0, _res.v0);
}
lean_dec(v_a_2997_);
lean_dec_ref(v_a_2996_);
lean_dec(v_a_2995_);
lean_dec_ref(v_a_2994_);
lean_dec(v_a_2993_);
return v_res_2999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalRhs(lean_object* v_x_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalRhs___redArg(v_a_3002_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalRhs___boxed(lean_object* v_x_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_){
_start:
{
lean_object* v_res_3022_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalRhs(v_x_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_, v_a_3019_, v_a_3020_);
v_res_3022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3022_, 0, _res.v0);
}
lean_dec(v_a_3020_);
lean_dec_ref(v_a_3019_);
lean_dec(v_a_3018_);
lean_dec_ref(v_a_3017_);
lean_dec(v_a_3016_);
lean_dec_ref(v_a_3015_);
lean_dec(v_a_3014_);
lean_dec_ref(v_a_3013_);
lean_dec(v_x_3012_);
return v_res_3022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1(){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3037_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3038_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__0));
v___x_3039_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2));
v___x_3040_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalRhs___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3037_, v___x_3038_, v___x_3039_, v___x_3040_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___boxed(lean_object* v_a_3043_){
_start:
{
lean_object* v_res_3044_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1();
v_res_3044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3044_, 0, _res.v0);
}
return v_res_3044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3(){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3071_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___closed__2));
v___x_3072_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3071_, v___x_3072_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___boxed(lean_object* v_a_3075_){
_start:
{
lean_object* v_res_3076_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3();
v_res_3076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3076_, 0, _res.v0);
}
return v_res_3076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg(lean_object* v_e_3077_, lean_object* v___y_3078_){
_start:
{
uint8_t v___x_3080_; 
v___x_3080_ = l_Lean_Expr_hasMVar(v_e_3077_);
if (v___x_3080_ == 0)
{
uint8_t v_tag_3081_; 
v_tag_3081_ = 0;
struct lean_results_1 _res = {v_e_3077_, v_tag_3081_};
return _res;
}
else
{
lean_object* v___x_3082_; lean_object* v_mctx_3083_; lean_object* v___x_3084_; lean_object* v_fst_3085_; lean_object* v_snd_3086_; lean_object* v___x_3087_; lean_object* v_cache_3088_; lean_object* v_zetaDeltaFVarIds_3089_; lean_object* v_postponed_3090_; lean_object* v_diag_3091_; lean_object* v___x_3093_; uint8_t v_isShared_3094_; uint8_t v_isSharedCheck_3100_; 
v___x_3082_ = lean_st_ref_get(v___y_3078_);
v_mctx_3083_ = lean_ctor_get(v___x_3082_, 0);
lean_inc_ref(v_mctx_3083_);
lean_dec(v___x_3082_);
v___x_3084_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3077_, v_mctx_3083_);
v_fst_3085_ = lean_ctor_get(v___x_3084_, 0);
lean_inc(v_fst_3085_);
v_snd_3086_ = lean_ctor_get(v___x_3084_, 1);
lean_inc(v_snd_3086_);
lean_dec_ref(v___x_3084_);
v___x_3087_ = lean_st_ref_take(v___y_3078_);
v_cache_3088_ = lean_ctor_get(v___x_3087_, 1);
v_zetaDeltaFVarIds_3089_ = lean_ctor_get(v___x_3087_, 2);
v_postponed_3090_ = lean_ctor_get(v___x_3087_, 3);
v_diag_3091_ = lean_ctor_get(v___x_3087_, 4);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3087_);
if (v_isSharedCheck_3100_ == 0)
{
lean_object* v_unused_3101_; 
v_unused_3101_ = lean_ctor_get(v___x_3087_, 0);
lean_dec(v_unused_3101_);
v___x_3093_ = v___x_3087_;
v_isShared_3094_ = v_isSharedCheck_3100_;
goto v_resetjp_3092_;
}
else
{
lean_inc(v_diag_3091_);
lean_inc(v_postponed_3090_);
lean_inc(v_zetaDeltaFVarIds_3089_);
lean_inc(v_cache_3088_);
lean_dec(v___x_3087_);
v___x_3093_ = lean_box(0);
v_isShared_3094_ = v_isSharedCheck_3100_;
goto v_resetjp_3092_;
}
v_resetjp_3092_:
{
lean_object* v___x_3096_; 
if (v_isShared_3094_ == 0)
{
lean_ctor_set(v___x_3093_, 0, v_snd_3086_);
v___x_3096_ = v___x_3093_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_snd_3086_);
lean_ctor_set(v_reuseFailAlloc_3099_, 1, v_cache_3088_);
lean_ctor_set(v_reuseFailAlloc_3099_, 2, v_zetaDeltaFVarIds_3089_);
lean_ctor_set(v_reuseFailAlloc_3099_, 3, v_postponed_3090_);
lean_ctor_set(v_reuseFailAlloc_3099_, 4, v_diag_3091_);
v___x_3096_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3097_; uint8_t v_tag_3098_; 
v___x_3097_ = lean_st_ref_put(v___y_3078_, v___x_3096_);
v_tag_3098_ = 0;
struct lean_results_1 _res = {v_fst_3085_, v_tag_3098_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg___boxed(lean_object* v_e_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
lean_object* v_res_3105_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg(v_e_3102_, v___y_3103_);
v_res_3105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3105_, 0, _res.v0);
}
lean_dec(v___y_3103_);
return v_res_3105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0(lean_object* v_e_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg(v_e_3106_, v___y_3112_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___boxed(lean_object* v_e_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_){
_start:
{
lean_object* v_res_3128_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0(v_e_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_);
v_res_3128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3128_, 0, _res.v0);
}
lean_dec(v___y_3126_);
lean_dec_ref(v___y_3125_);
lean_dec(v___y_3124_);
lean_dec_ref(v___y_3123_);
lean_dec(v___y_3122_);
lean_dec_ref(v___y_3121_);
lean_dec(v___y_3120_);
lean_dec_ref(v___y_3119_);
return v_res_3128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0(lean_object* v_x_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_){
_start:
{
lean_object* v___x_3139_; 
lean_inc(v___y_3133_);
lean_inc_ref(v___y_3132_);
lean_inc(v___y_3131_);
lean_inc_ref(v___y_3130_);
v___x_3139_ = lean_apply_9(v_x_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3139_);
lean_dec_ref(v___x_3139_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0___boxed(lean_object* v_x_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_){
_start:
{
lean_object* v_res_3150_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0(v_x_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_);
v_res_3150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3150_, 0, _res.v0);
}
lean_dec(v___y_3144_);
lean_dec_ref(v___y_3143_);
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
return v_res_3150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg(lean_object* v_mvarId_3151_, lean_object* v_x_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_){
_start:
{
lean_object* v___f_3162_; lean_object* v___y_3163_; uint8_t v___y_3164_; 
lean_inc(v___y_3156_);
lean_inc_ref(v___y_3155_);
lean_inc(v___y_3154_);
lean_inc_ref(v___y_3153_);
v___f_3162_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_3162_, 0, v_x_3152_);
lean_closure_set(v___f_3162_, 1, v___y_3153_);
lean_closure_set(v___f_3162_, 2, v___y_3154_);
lean_closure_set(v___f_3162_, 3, v___y_3155_);
lean_closure_set(v___f_3162_, 4, v___y_3156_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3151_, v___f_3162_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_);
v___y_3163_ = _res.v0;
v___y_3164_ = _res.v1;
}
if (v___y_3164_ == 0)
{
struct lean_results_1 _res = {v___y_3163_, v___y_3164_};
return _res;
}
else
{
uint8_t v_tag_3165_; 
v_tag_3165_ = 1;
struct lean_results_1 _res = {v___y_3163_, v_tag_3165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg___boxed(lean_object* v_mvarId_3166_, lean_object* v_x_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
lean_object* v_res_3177_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg(v_mvarId_3166_, v_x_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v_res_3177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3177_, 0, _res.v0);
}
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
return v_res_3177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3(lean_object* v_00_u03b1_3178_, lean_object* v_mvarId_3179_, lean_object* v_x_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg(v_mvarId_3179_, v_x_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___boxed(lean_object* v_00_u03b1_3192_, lean_object* v_mvarId_3193_, lean_object* v_x_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_){
_start:
{
lean_object* v_res_3204_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3(v_00_u03b1_3192_, v_mvarId_3193_, v_x_3194_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
v_res_3204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3204_, 0, _res.v0);
}
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3197_);
lean_dec(v___y_3196_);
lean_dec_ref(v___y_3195_);
return v_res_3204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg(lean_object* v_msg_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v_ref_3211_; lean_object* v___y_3212_; uint8_t v___y_3213_; lean_object* v___x_3214_; uint8_t v_tag_3215_; 
v_ref_3211_ = lean_ctor_get(v___y_3208_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0_spec__0(v_msg_3205_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_);
v___y_3212_ = _res.v0;
v___y_3213_ = _res.v1;
}
lean_inc(v_ref_3211_);
v___x_3214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3214_, 0, v_ref_3211_);
lean_ctor_set(v___x_3214_, 1, v___y_3212_);
v_tag_3215_ = 1;
struct lean_results_1 _res = {v___x_3214_, v_tag_3215_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg___boxed(lean_object* v_msg_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_){
_start:
{
lean_object* v_res_3222_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg(v_msg_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v_res_3222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3222_, 0, _res.v0);
}
lean_dec(v___y_3220_);
lean_dec_ref(v___y_3219_);
lean_dec(v___y_3218_);
lean_dec_ref(v___y_3217_);
return v_res_3222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg(lean_object* v_mvarId_3223_, lean_object* v_val_3224_, lean_object* v___y_3225_){
_start:
{
lean_object* v___x_3227_; lean_object* v_mctx_3228_; lean_object* v_cache_3229_; lean_object* v_zetaDeltaFVarIds_3230_; lean_object* v_postponed_3231_; lean_object* v_diag_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3261_; 
v___x_3227_ = lean_st_ref_take(v___y_3225_);
v_mctx_3228_ = lean_ctor_get(v___x_3227_, 0);
v_cache_3229_ = lean_ctor_get(v___x_3227_, 1);
v_zetaDeltaFVarIds_3230_ = lean_ctor_get(v___x_3227_, 2);
v_postponed_3231_ = lean_ctor_get(v___x_3227_, 3);
v_diag_3232_ = lean_ctor_get(v___x_3227_, 4);
v_isSharedCheck_3261_ = !lean_is_exclusive(v___x_3227_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3234_ = v___x_3227_;
v_isShared_3235_ = v_isSharedCheck_3261_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_diag_3232_);
lean_inc(v_postponed_3231_);
lean_inc(v_zetaDeltaFVarIds_3230_);
lean_inc(v_cache_3229_);
lean_inc(v_mctx_3228_);
lean_dec(v___x_3227_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3261_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v_depth_3236_; lean_object* v_levelAssignDepth_3237_; lean_object* v_lmvarCounter_3238_; lean_object* v_mvarCounter_3239_; lean_object* v_lDecls_3240_; lean_object* v_decls_3241_; lean_object* v_userNames_3242_; lean_object* v_lAssignment_3243_; lean_object* v_eAssignment_3244_; lean_object* v_dAssignment_3245_; lean_object* v_instanceTypedMVars_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3260_; 
v_depth_3236_ = lean_ctor_get(v_mctx_3228_, 0);
v_levelAssignDepth_3237_ = lean_ctor_get(v_mctx_3228_, 1);
v_lmvarCounter_3238_ = lean_ctor_get(v_mctx_3228_, 2);
v_mvarCounter_3239_ = lean_ctor_get(v_mctx_3228_, 3);
v_lDecls_3240_ = lean_ctor_get(v_mctx_3228_, 4);
v_decls_3241_ = lean_ctor_get(v_mctx_3228_, 5);
v_userNames_3242_ = lean_ctor_get(v_mctx_3228_, 6);
v_lAssignment_3243_ = lean_ctor_get(v_mctx_3228_, 7);
v_eAssignment_3244_ = lean_ctor_get(v_mctx_3228_, 8);
v_dAssignment_3245_ = lean_ctor_get(v_mctx_3228_, 9);
v_instanceTypedMVars_3246_ = lean_ctor_get(v_mctx_3228_, 10);
v_isSharedCheck_3260_ = !lean_is_exclusive(v_mctx_3228_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3248_ = v_mctx_3228_;
v_isShared_3249_ = v_isSharedCheck_3260_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_instanceTypedMVars_3246_);
lean_inc(v_dAssignment_3245_);
lean_inc(v_eAssignment_3244_);
lean_inc(v_lAssignment_3243_);
lean_inc(v_userNames_3242_);
lean_inc(v_decls_3241_);
lean_inc(v_lDecls_3240_);
lean_inc(v_mvarCounter_3239_);
lean_inc(v_lmvarCounter_3238_);
lean_inc(v_levelAssignDepth_3237_);
lean_inc(v_depth_3236_);
lean_dec(v_mctx_3228_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3260_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3253_; 
v___x_3250_ = lean_box(0);
v___x_3251_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1_spec__1___redArg(v_eAssignment_3244_, v_mvarId_3223_, v_val_3224_);
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 8, v___x_3251_);
v___x_3253_ = v___x_3248_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_depth_3236_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_levelAssignDepth_3237_);
lean_ctor_set(v_reuseFailAlloc_3259_, 2, v_lmvarCounter_3238_);
lean_ctor_set(v_reuseFailAlloc_3259_, 3, v_mvarCounter_3239_);
lean_ctor_set(v_reuseFailAlloc_3259_, 4, v_lDecls_3240_);
lean_ctor_set(v_reuseFailAlloc_3259_, 5, v_decls_3241_);
lean_ctor_set(v_reuseFailAlloc_3259_, 6, v_userNames_3242_);
lean_ctor_set(v_reuseFailAlloc_3259_, 7, v_lAssignment_3243_);
lean_ctor_set(v_reuseFailAlloc_3259_, 8, v___x_3251_);
lean_ctor_set(v_reuseFailAlloc_3259_, 9, v_dAssignment_3245_);
lean_ctor_set(v_reuseFailAlloc_3259_, 10, v_instanceTypedMVars_3246_);
v___x_3253_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
lean_object* v___x_3255_; 
if (v_isShared_3235_ == 0)
{
lean_ctor_set(v___x_3234_, 0, v___x_3253_);
v___x_3255_ = v___x_3234_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3253_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_cache_3229_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v_zetaDeltaFVarIds_3230_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_postponed_3231_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v_diag_3232_);
v___x_3255_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; uint8_t v_tag_3257_; 
v___x_3256_ = lean_st_ref_put(v___y_3225_, v___x_3255_);
v_tag_3257_ = 0;
struct lean_results_1 _res = {v___x_3250_, v_tag_3257_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg___boxed(lean_object* v_mvarId_3262_, lean_object* v_val_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg(v_mvarId_3262_, v_val_3263_, v___y_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v___y_3264_);
return v_res_3266_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; 
v___x_3269_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__1));
v___x_3270_ = l_Lean_stringToMessageData(v___x_3269_);
return v___x_3270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0(lean_object* v_a_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v___y_3281_; uint8_t v___y_3282_; 
lean_inc(v_a_3271_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhsRhsCore(v_a_3271_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
v___y_3281_ = _res.v0;
v___y_3282_ = _res.v1;
}
if (v___y_3282_ == 0)
{
lean_object* v_fst_3283_; lean_object* v_snd_3284_; lean_object* v___x_3286_; uint8_t v_isShared_3287_; uint8_t v_isSharedCheck_3326_; 
v_fst_3283_ = lean_ctor_get(v___y_3281_, 0);
v_snd_3284_ = lean_ctor_get(v___y_3281_, 1);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___y_3281_);
if (v_isSharedCheck_3326_ == 0)
{
v___x_3286_ = v___y_3281_;
v_isShared_3287_ = v_isSharedCheck_3326_;
goto v_resetjp_3285_;
}
else
{
lean_inc(v_snd_3284_);
lean_inc(v_fst_3283_);
lean_dec(v___y_3281_);
v___x_3286_ = lean_box(0);
v_isShared_3287_ = v_isSharedCheck_3326_;
goto v_resetjp_3285_;
}
v_resetjp_3285_:
{
lean_object* v___y_3288_; uint8_t v___y_3289_; lean_object* v___x_3290_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_evalFun_spec__0___redArg(v_fst_3283_, v___y_3277_);
v___y_3288_ = _res.v0;
v___y_3289_ = _res.v1;
}
v___x_3290_ = l_Lean_Expr_cleanupAnnotations(v___y_3288_);
lean_dec(v___y_3288_);
if (lean_ptr_tag(v___x_3290_) == 5)
{
lean_object* v_fn_3291_; lean_object* v_arg_3292_; lean_object* v___x_3293_; lean_object* v___y_3294_; uint8_t v___y_3295_; 
lean_del_object(v___x_3286_);
v_fn_3291_ = lean_ctor_get(v___x_3290_, 0);
lean_inc_ref(v_fn_3291_);
v_arg_3292_ = lean_ctor_get(v___x_3290_, 1);
lean_inc_ref(v_arg_3292_);
lean_dec_ref_known(v___x_3290_, 2);
v___x_3293_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v_fn_3291_, v___x_3293_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
v___y_3294_ = _res.v0;
v___y_3295_ = _res.v1;
}
if (v___y_3295_ == 0)
{
lean_object* v_fst_3296_; lean_object* v_snd_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3317_; 
v_fst_3296_ = lean_ctor_get(v___y_3294_, 0);
v_snd_3297_ = lean_ctor_get(v___y_3294_, 1);
v_isSharedCheck_3317_ = !lean_is_exclusive(v___y_3294_);
if (v_isSharedCheck_3317_ == 0)
{
v___x_3299_ = v___y_3294_;
v_isShared_3300_ = v_isSharedCheck_3317_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_snd_3297_);
lean_inc(v_fst_3296_);
lean_dec(v___y_3294_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3317_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
lean_object* v___y_3301_; uint8_t v___y_3302_; 
lean_inc_ref(v_arg_3292_);
lean_inc(v_snd_3297_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_snd_3297_, v_arg_3292_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
v___y_3301_ = _res.v0;
v___y_3302_ = _res.v1;
}
if (v___y_3302_ == 0)
{
lean_object* v___y_3303_; uint8_t v___y_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___y_3307_; uint8_t v___y_3308_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg(v_a_3271_, v___y_3301_, v___y_3277_);
v___y_3303_ = _res.v0;
v___y_3304_ = _res.v1;
}
lean_dec(v___y_3303_);
v___x_3305_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__0));
v___x_3306_ = l_Lean_Expr_app___override(v_fst_3296_, v_arg_3292_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v___x_3305_, v_snd_3284_, v___x_3306_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
v___y_3307_ = _res.v0;
v___y_3308_ = _res.v1;
}
if (v___y_3308_ == 0)
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3312_; 
lean_dec(v___y_3307_);
v___x_3309_ = l_Lean_Expr_mvarId_x21(v_snd_3297_);
lean_dec(v_snd_3297_);
v___x_3310_ = lean_box(0);
if (v_isShared_3300_ == 0)
{
lean_ctor_set_tag(v___x_3299_, 1);
lean_ctor_set(v___x_3299_, 1, v___x_3310_);
lean_ctor_set(v___x_3299_, 0, v___x_3309_);
v___x_3312_ = v___x_3299_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v___x_3309_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v___x_3310_);
v___x_3312_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_3312_, v___y_3273_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
}
}
else
{
lean_del_object(v___x_3299_);
lean_dec(v_snd_3297_);
struct lean_results_1 _res = {v___y_3307_, v___y_3308_};
return _res;
}
}
else
{
uint8_t v_tag_3316_; 
lean_del_object(v___x_3299_);
lean_dec(v_snd_3297_);
lean_dec(v_fst_3296_);
lean_dec_ref(v_arg_3292_);
lean_dec(v_snd_3284_);
lean_dec(v_a_3271_);
v_tag_3316_ = 1;
struct lean_results_1 _res = {v___y_3301_, v_tag_3316_};
return _res;
}
}
}
else
{
uint8_t v_tag_3318_; 
lean_dec_ref(v_arg_3292_);
lean_dec(v_snd_3284_);
lean_dec(v_a_3271_);
v_tag_3318_ = 1;
struct lean_results_1 _res = {v___y_3294_, v_tag_3318_};
return _res;
}
}
else
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3322_; 
lean_dec(v_snd_3284_);
lean_dec(v_a_3271_);
v___x_3319_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2, &l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___closed__2);
v___x_3320_ = l_Lean_indentExpr(v___x_3290_);
if (v_isShared_3287_ == 0)
{
lean_ctor_set_tag(v___x_3286_, 8);
lean_ctor_set(v___x_3286_, 1, v___x_3320_);
lean_ctor_set(v___x_3286_, 0, v___x_3319_);
v___x_3322_ = v___x_3286_;
goto v_reusejp_3321_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v___x_3319_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v___x_3320_);
v___x_3322_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3321_;
}
v_reusejp_3321_:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg(v___x_3322_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
}
}
}
}
else
{
uint8_t v_tag_3327_; 
lean_dec(v_a_3271_);
v_tag_3327_ = 1;
struct lean_results_1 _res = {v___y_3281_, v_tag_3327_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___boxed(lean_object* v_a_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
lean_object* v_res_3338_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0(v_a_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
v_res_3338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3338_, 0, _res.v0);
}
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
lean_dec(v___y_3334_);
lean_dec_ref(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec(v___y_3330_);
lean_dec_ref(v___y_3329_);
return v_res_3338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun___redArg(lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_){
_start:
{
lean_object* v___y_3348_; uint8_t v___y_3349_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_3340_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_);
v___y_3348_ = _res.v0;
v___y_3349_ = _res.v1;
}
if (v___y_3349_ == 0)
{
lean_object* v___f_3350_; 
lean_inc(v___y_3348_);
v___f_3350_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalFun___redArg___lam__0___boxed), 10, 1);
lean_closure_set(v___f_3350_, 0, v___y_3348_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_evalFun_spec__3___redArg(v___y_3348_, v___f_3350_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_);
}
else
{
uint8_t v_tag_3353_; 
v_tag_3353_ = 1;
struct lean_results_1 _res = {v___y_3348_, v_tag_3353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___redArg___boxed(lean_object* v_a_3354_, lean_object* v_a_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v_res_3363_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalFun___redArg(v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_);
v_res_3363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3363_, 0, _res.v0);
}
lean_dec(v_a_3361_);
lean_dec_ref(v_a_3360_);
lean_dec(v_a_3359_);
lean_dec_ref(v_a_3358_);
lean_dec(v_a_3357_);
lean_dec_ref(v_a_3356_);
lean_dec(v_a_3355_);
lean_dec_ref(v_a_3354_);
return v_res_3363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalFun(lean_object* v_x_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_){
_start:
{
return l_Lean_Elab_Tactic_Conv_evalFun___redArg(v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalFun___boxed(lean_object* v_x_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_){
_start:
{
lean_object* v_res_3386_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalFun(v_x_3376_, v_a_3377_, v_a_3378_, v_a_3379_, v_a_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_);
v_res_3386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3386_, 0, _res.v0);
}
lean_dec(v_a_3384_);
lean_dec_ref(v_a_3383_);
lean_dec(v_a_3382_);
lean_dec_ref(v_a_3381_);
lean_dec(v_a_3380_);
lean_dec_ref(v_a_3379_);
lean_dec(v_a_3378_);
lean_dec_ref(v_a_3377_);
lean_dec(v_x_3376_);
return v_res_3386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1(lean_object* v_mvarId_3387_, lean_object* v_val_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___redArg(v_mvarId_3387_, v_val_3388_, v___y_3394_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1___boxed(lean_object* v_mvarId_3400_, lean_object* v_val_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_){
_start:
{
lean_object* v_res_3411_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalFun_spec__1(v_mvarId_3400_, v_val_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_);
v_res_3411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3411_, 0, _res.v0);
}
lean_dec(v___y_3409_);
lean_dec_ref(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec_ref(v___y_3406_);
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
return v_res_3411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2(lean_object* v_00_u03b1_3412_, lean_object* v_msg_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___redArg(v_msg_3413_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2___boxed(lean_object* v_00_u03b1_3425_, lean_object* v_msg_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_){
_start:
{
lean_object* v_res_3436_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalFun_spec__2(v_00_u03b1_3425_, v_msg_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v_res_3436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3436_, 0, _res.v0);
}
lean_dec(v___y_3434_);
lean_dec_ref(v___y_3433_);
lean_dec(v___y_3432_);
lean_dec_ref(v___y_3431_);
lean_dec(v___y_3430_);
lean_dec_ref(v___y_3429_);
lean_dec(v___y_3428_);
lean_dec_ref(v___y_3427_);
return v_res_3436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1(){
_start:
{
lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3451_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3452_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__0));
v___x_3453_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2));
v___x_3454_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalFun___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3451_, v___x_3452_, v___x_3453_, v___x_3454_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___boxed(lean_object* v_a_3457_){
_start:
{
lean_object* v_res_3458_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1();
v_res_3458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3458_, 0, _res.v0);
}
return v_res_3458_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3(){
_start:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
v___x_3485_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___closed__2));
v___x_3486_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3485_, v___x_3486_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___boxed(lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3();
v_res_3490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3490_, 0, _res.v0);
}
return v_res_3490_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3492_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__0));
v___x_3493_ = l_Lean_stringToMessageData(v___x_3492_);
return v___x_3493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0(lean_object* v___x_3494_, lean_object* v_declName_3495_, lean_object* v_type_3496_, lean_object* v_value_3497_, lean_object* v_rhs_3498_, lean_object* v_a_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_){
_start:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
lean_inc_ref(v_a_3499_);
v___x_3505_ = l_Lean_Expr_app___override(v___x_3494_, v_a_3499_);
v___x_3506_ = lean_infer_type(v___x_3505_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
if (lean_ptr_tag(v___x_3506_) == 0)
{
lean_object* v_a_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3548_; 
v_a_3507_ = lean_ctor_get(v___x_3506_, 0);
v_isSharedCheck_3548_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3548_ == 0)
{
v___x_3509_ = v___x_3506_;
v_isShared_3510_ = v_isSharedCheck_3548_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_a_3507_);
lean_dec(v___x_3506_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3548_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; uint8_t v___x_3515_; uint8_t v___x_3516_; lean_object* v___y_3517_; uint8_t v___y_3518_; 
v___x_3511_ = lean_unsigned_to_nat(1u);
v___x_3512_ = lean_mk_empty_array_with_capacity(v___x_3511_);
v___x_3513_ = lean_array_push(v___x_3512_, v_a_3499_);
v___x_3514_ = 0;
v___x_3515_ = 1;
v___x_3516_ = 1;
lean_inc(v_a_3507_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3513_, v_a_3507_, v___x_3514_, v___x_3515_, v___x_3514_, v___x_3515_, v___x_3516_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3517_ = _res.v0;
v___y_3518_ = _res.v1;
}
if (v___y_3518_ == 0)
{
lean_object* v___y_3519_; uint8_t v___y_3520_; 
lean_inc(v_a_3507_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_3507_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3519_ = _res.v0;
v___y_3520_ = _res.v1;
}
if (v___y_3520_ == 0)
{
lean_object* v___x_3522_; 
if (v_isShared_3510_ == 0)
{
lean_ctor_set_tag(v___x_3509_, 1);
v___x_3522_ = v___x_3509_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v_a_3507_);
v___x_3522_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
uint8_t v___x_3523_; lean_object* v___x_3524_; lean_object* v___y_3525_; uint8_t v___y_3526_; 
v___x_3523_ = 0;
v___x_3524_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3522_, v___x_3523_, v___x_3524_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3525_ = _res.v0;
v___y_3526_ = _res.v1;
}
if (v___y_3526_ == 0)
{
lean_object* v___y_3527_; uint8_t v___y_3528_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3513_, v___y_3525_, v___x_3514_, v___x_3515_, v___x_3514_, v___x_3515_, v___x_3516_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3527_ = _res.v0;
v___y_3528_ = _res.v1;
}
lean_dec_ref(v___x_3513_);
if (v___y_3528_ == 0)
{
lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___y_3535_; uint8_t v___y_3536_; 
v___x_3533_ = l_Lean_Expr_bindingBody_x21(v___y_3527_);
v___x_3534_ = l_Lean_Expr_letE___override(v_declName_3495_, v_type_3496_, v_value_3497_, v___x_3533_, v___x_3514_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_rhs_3498_, v___x_3534_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3535_ = _res.v0;
v___y_3536_ = _res.v1;
}
if (v___y_3536_ == 0)
{
uint8_t v___x_3537_; 
v___x_3537_ = lean_unbox(v___y_3535_);
lean_dec(v___y_3535_);
if (v___x_3537_ == 0)
{
lean_object* v___x_3538_; lean_object* v___y_3539_; uint8_t v___y_3540_; uint8_t v_tag_3541_; 
lean_dec(v___y_3527_);
lean_dec(v___y_3519_);
lean_dec(v___y_3517_);
v___x_3538_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1, &l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_3538_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v___y_3539_ = _res.v0;
v___y_3540_ = _res.v1;
}
v_tag_3541_ = 1;
struct lean_results_1 _res = {v___y_3539_, v_tag_3541_};
return _res;
}
else
{
goto v___jp_3529_;
}
}
else
{
uint8_t v_tag_3542_; 
lean_dec(v___y_3527_);
lean_dec(v___y_3519_);
lean_dec(v___y_3517_);
v_tag_3542_ = 1;
struct lean_results_1 _res = {v___y_3535_, v_tag_3542_};
return _res;
}
v___jp_3529_:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; uint8_t v_tag_3532_; 
v___x_3530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3530_, 0, v___y_3519_);
lean_ctor_set(v___x_3530_, 1, v___y_3527_);
v___x_3531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3531_, 0, v___y_3517_);
lean_ctor_set(v___x_3531_, 1, v___x_3530_);
v_tag_3532_ = 0;
struct lean_results_1 _res = {v___x_3531_, v_tag_3532_};
return _res;
}
}
else
{
uint8_t v_tag_3543_; 
lean_dec(v___y_3519_);
lean_dec(v___y_3517_);
lean_dec_ref(v_rhs_3498_);
lean_dec_ref(v_value_3497_);
lean_dec_ref(v_type_3496_);
lean_dec(v_declName_3495_);
v_tag_3543_ = 1;
struct lean_results_1 _res = {v___y_3527_, v_tag_3543_};
return _res;
}
}
else
{
uint8_t v_tag_3544_; 
lean_dec(v___y_3519_);
lean_dec(v___y_3517_);
lean_dec_ref(v___x_3513_);
lean_dec_ref(v_rhs_3498_);
lean_dec_ref(v_value_3497_);
lean_dec_ref(v_type_3496_);
lean_dec(v_declName_3495_);
v_tag_3544_ = 1;
struct lean_results_1 _res = {v___y_3525_, v_tag_3544_};
return _res;
}
}
}
else
{
uint8_t v_tag_3546_; 
lean_dec(v___y_3517_);
lean_dec_ref(v___x_3513_);
lean_del_object(v___x_3509_);
lean_dec(v_a_3507_);
lean_dec_ref(v_rhs_3498_);
lean_dec_ref(v_value_3497_);
lean_dec_ref(v_type_3496_);
lean_dec(v_declName_3495_);
v_tag_3546_ = 1;
struct lean_results_1 _res = {v___y_3519_, v_tag_3546_};
return _res;
}
}
else
{
uint8_t v_tag_3547_; 
lean_dec_ref(v___x_3513_);
lean_del_object(v___x_3509_);
lean_dec(v_a_3507_);
lean_dec_ref(v_rhs_3498_);
lean_dec_ref(v_value_3497_);
lean_dec_ref(v_type_3496_);
lean_dec(v_declName_3495_);
v_tag_3547_ = 1;
struct lean_results_1 _res = {v___y_3517_, v_tag_3547_};
return _res;
}
}
}
else
{
lean_object* v_a_3549_; uint8_t v_tag_3550_; 
lean_dec_ref(v_a_3499_);
lean_dec_ref(v_rhs_3498_);
lean_dec_ref(v_value_3497_);
lean_dec_ref(v_type_3496_);
lean_dec(v_declName_3495_);
v_a_3549_ = lean_ctor_get(v___x_3506_, 0);
lean_inc(v_a_3549_);
lean_dec_ref_known(v___x_3506_, 1);
v_tag_3550_ = 1;
struct lean_results_1 _res = {v_a_3549_, v_tag_3550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___boxed(lean_object* v___x_3551_, lean_object* v_declName_3552_, lean_object* v_type_3553_, lean_object* v_value_3554_, lean_object* v_rhs_3555_, lean_object* v_a_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_){
_start:
{
lean_object* v_res_3562_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0(v___x_3551_, v_declName_3552_, v_type_3553_, v_value_3554_, v_rhs_3555_, v_a_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_);
v_res_3562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3562_, 0, _res.v0);
}
lean_dec(v___y_3560_);
lean_dec_ref(v___y_3559_);
lean_dec(v___y_3558_);
lean_dec_ref(v___y_3557_);
return v_res_3562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1(lean_object* v___x_3563_, lean_object* v_snd_3564_, lean_object* v_x_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_){
_start:
{
lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___y_3576_; uint8_t v___y_3577_; 
v___x_3571_ = lean_unsigned_to_nat(1u);
v___x_3572_ = lean_mk_empty_array_with_capacity(v___x_3571_);
v___x_3573_ = lean_array_push(v___x_3572_, v_x_3565_);
lean_inc_ref_n(v___x_3573_, 2);
v___x_3574_ = l_Lean_Expr_beta(v___x_3563_, v___x_3573_);
v___x_3575_ = l_Lean_Expr_beta(v_snd_3564_, v___x_3573_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_3574_, v___x_3575_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_);
v___y_3576_ = _res.v0;
v___y_3577_ = _res.v1;
}
if (v___y_3577_ == 0)
{
lean_object* v___x_3578_; lean_object* v___y_3579_; uint8_t v___y_3580_; 
v___x_3578_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_3576_, v___x_3578_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_);
v___y_3579_ = _res.v0;
v___y_3580_ = _res.v1;
}
if (v___y_3580_ == 0)
{
uint8_t v___x_3581_; uint8_t v___x_3582_; uint8_t v___x_3583_; lean_object* v___y_3584_; uint8_t v___y_3585_; 
v___x_3581_ = 0;
v___x_3582_ = 1;
v___x_3583_ = 1;
lean_inc(v___y_3579_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3573_, v___y_3579_, v___x_3581_, v___x_3582_, v___x_3581_, v___x_3582_, v___x_3583_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_);
v___y_3584_ = _res.v0;
v___y_3585_ = _res.v1;
}
lean_dec_ref(v___x_3573_);
if (v___y_3585_ == 0)
{
lean_object* v___x_3586_; lean_object* v___x_3587_; uint8_t v_tag_3588_; 
v___x_3586_ = l_Lean_Expr_mvarId_x21(v___y_3579_);
lean_dec(v___y_3579_);
v___x_3587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3587_, 0, v___y_3584_);
lean_ctor_set(v___x_3587_, 1, v___x_3586_);
v_tag_3588_ = 0;
struct lean_results_1 _res = {v___x_3587_, v_tag_3588_};
return _res;
}
else
{
uint8_t v_tag_3589_; 
lean_dec(v___y_3579_);
v_tag_3589_ = 1;
struct lean_results_1 _res = {v___y_3584_, v_tag_3589_};
return _res;
}
}
else
{
uint8_t v_tag_3590_; 
lean_dec_ref(v___x_3573_);
v_tag_3590_ = 1;
struct lean_results_1 _res = {v___y_3579_, v_tag_3590_};
return _res;
}
}
else
{
uint8_t v_tag_3591_; 
lean_dec_ref(v___x_3573_);
v_tag_3591_ = 1;
struct lean_results_1 _res = {v___y_3576_, v_tag_3591_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1___boxed(lean_object* v___x_3592_, lean_object* v_snd_3593_, lean_object* v_x_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_){
_start:
{
lean_object* v_res_3600_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1(v___x_3592_, v_snd_3593_, v_x_3594_, v___y_3595_, v___y_3596_, v___y_3597_, v___y_3598_);
v_res_3600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3600_, 0, _res.v0);
}
lean_dec(v___y_3598_);
lean_dec_ref(v___y_3597_);
lean_dec(v___y_3596_);
lean_dec_ref(v___y_3595_);
return v_res_3600_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3(void){
_start:
{
lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3605_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__2));
v___x_3606_ = l_Lean_stringToMessageData(v___x_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f(lean_object* v_mvarId_3607_, lean_object* v_lhs_3608_, lean_object* v_rhs_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_){
_start:
{
if (lean_ptr_tag(v_lhs_3608_) == 8)
{
lean_object* v_declName_3615_; lean_object* v_type_3616_; lean_object* v_value_3617_; lean_object* v_body_3618_; lean_object* v___y_3619_; uint8_t v___y_3620_; 
v_declName_3615_ = lean_ctor_get(v_lhs_3608_, 0);
lean_inc(v_declName_3615_);
v_type_3616_ = lean_ctor_get(v_lhs_3608_, 1);
lean_inc_ref_n(v_type_3616_, 2);
v_value_3617_ = lean_ctor_get(v_lhs_3608_, 2);
lean_inc_ref(v_value_3617_);
v_body_3618_ = lean_ctor_get(v_lhs_3608_, 3);
lean_inc_ref(v_body_3618_);
lean_dec_ref_known(v_lhs_3608_, 4);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_3616_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_);
v___y_3619_ = _res.v0;
v___y_3620_ = _res.v1;
}
if (v___y_3620_ == 0)
{
uint8_t v___x_3621_; lean_object* v___x_3622_; lean_object* v___f_3623_; lean_object* v___y_3625_; lean_object* v___y_3626_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3667_; uint8_t v___y_3668_; 
v___x_3621_ = 0;
lean_inc_ref_n(v_type_3616_, 2);
lean_inc_n(v_declName_3615_, 2);
v___x_3622_ = l_Lean_mkLambda(v_declName_3615_, v___x_3621_, v_type_3616_, v_body_3618_);
lean_inc_ref(v_value_3617_);
lean_inc_ref_n(v___x_3622_, 2);
v___f_3623_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__0___boxed), 11, 5);
lean_closure_set(v___f_3623_, 0, v___x_3622_);
lean_closure_set(v___f_3623_, 1, v_declName_3615_);
lean_closure_set(v___f_3623_, 2, v_type_3616_);
lean_closure_set(v___f_3623_, 3, v_value_3617_);
lean_closure_set(v___f_3623_, 4, v_rhs_3609_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___x_3622_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_);
v___y_3667_ = _res.v0;
v___y_3668_ = _res.v1;
}
if (v___y_3668_ == 0)
{
uint8_t v___x_3669_; 
v___x_3669_ = lean_unbox(v___y_3667_);
lean_dec(v___y_3667_);
if (v___x_3669_ == 0)
{
lean_object* v___x_3670_; lean_object* v___y_3671_; uint8_t v___y_3672_; uint8_t v_tag_3673_; 
lean_dec_ref(v___f_3623_);
lean_dec_ref(v___x_3622_);
lean_dec(v___y_3619_);
lean_dec_ref(v_value_3617_);
lean_dec_ref(v_type_3616_);
lean_dec(v_declName_3615_);
lean_dec(v_mvarId_3607_);
v___x_3670_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3, &l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3_once, _init_l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_3670_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_);
v___y_3671_ = _res.v0;
v___y_3672_ = _res.v1;
}
v_tag_3673_ = 1;
struct lean_results_1 _res = {v___y_3671_, v_tag_3673_};
return _res;
}
else
{
v___y_3625_ = v_a_3610_;
v___y_3626_ = v_a_3611_;
v___y_3627_ = v_a_3612_;
v___y_3628_ = v_a_3613_;
goto v___jp_3624_;
}
}
else
{
uint8_t v_tag_3674_; 
lean_dec_ref(v___f_3623_);
lean_dec_ref(v___x_3622_);
lean_dec(v___y_3619_);
lean_dec_ref(v_value_3617_);
lean_dec_ref(v_type_3616_);
lean_dec(v_declName_3615_);
lean_dec(v_mvarId_3607_);
v_tag_3674_ = 1;
struct lean_results_1 _res = {v___y_3667_, v_tag_3674_};
return _res;
}
v___jp_3624_:
{
lean_object* v___y_3629_; uint8_t v___y_3630_; 
lean_inc_ref(v_type_3616_);
lean_inc(v_declName_3615_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(v_declName_3615_, v_type_3616_, v___f_3623_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_);
v___y_3629_ = _res.v0;
v___y_3630_ = _res.v1;
}
if (v___y_3630_ == 0)
{
lean_object* v_snd_3631_; lean_object* v_fst_3632_; lean_object* v_fst_3633_; lean_object* v_snd_3634_; lean_object* v___x_3636_; uint8_t v_isShared_3637_; uint8_t v_isSharedCheck_3665_; 
v_snd_3631_ = lean_ctor_get(v___y_3629_, 1);
lean_inc(v_snd_3631_);
v_fst_3632_ = lean_ctor_get(v___y_3629_, 0);
lean_inc(v_fst_3632_);
lean_dec(v___y_3629_);
v_fst_3633_ = lean_ctor_get(v_snd_3631_, 0);
v_snd_3634_ = lean_ctor_get(v_snd_3631_, 1);
v_isSharedCheck_3665_ = !lean_is_exclusive(v_snd_3631_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3636_ = v_snd_3631_;
v_isShared_3637_ = v_isSharedCheck_3665_;
goto v_resetjp_3635_;
}
else
{
lean_inc(v_snd_3634_);
lean_inc(v_fst_3633_);
lean_dec(v_snd_3631_);
v___x_3636_ = lean_box(0);
v_isShared_3637_ = v_isSharedCheck_3665_;
goto v_resetjp_3635_;
}
v_resetjp_3635_:
{
lean_object* v___f_3638_; lean_object* v___y_3639_; uint8_t v___y_3640_; 
lean_inc(v_snd_3634_);
lean_inc_ref(v___x_3622_);
v___f_3638_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___lam__1___boxed), 8, 2);
lean_closure_set(v___f_3638_, 0, v___x_3622_);
lean_closure_set(v___f_3638_, 1, v_snd_3634_);
lean_inc_ref(v_type_3616_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0___redArg(v_declName_3615_, v_type_3616_, v___f_3638_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_);
v___y_3639_ = _res.v0;
v___y_3640_ = _res.v1;
}
if (v___y_3640_ == 0)
{
lean_object* v_fst_3641_; lean_object* v_snd_3642_; lean_object* v___x_3644_; uint8_t v_isShared_3645_; uint8_t v_isSharedCheck_3663_; 
v_fst_3641_ = lean_ctor_get(v___y_3639_, 0);
v_snd_3642_ = lean_ctor_get(v___y_3639_, 1);
v_isSharedCheck_3663_ = !lean_is_exclusive(v___y_3639_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3644_ = v___y_3639_;
v_isShared_3645_ = v_isSharedCheck_3663_;
goto v_resetjp_3643_;
}
else
{
lean_inc(v_snd_3642_);
lean_inc(v_fst_3641_);
lean_dec(v___y_3639_);
v___x_3644_ = lean_box(0);
v_isShared_3645_ = v_isSharedCheck_3663_;
goto v_resetjp_3643_;
}
v_resetjp_3643_:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3649_; 
v___x_3646_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___closed__1));
v___x_3647_ = lean_box(0);
if (v_isShared_3645_ == 0)
{
lean_ctor_set_tag(v___x_3644_, 1);
lean_ctor_set(v___x_3644_, 1, v___x_3647_);
lean_ctor_set(v___x_3644_, 0, v_fst_3633_);
v___x_3649_ = v___x_3644_;
goto v_reusejp_3648_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_fst_3633_);
lean_ctor_set(v_reuseFailAlloc_3662_, 1, v___x_3647_);
v___x_3649_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3648_;
}
v_reusejp_3648_:
{
lean_object* v___x_3651_; 
if (v_isShared_3637_ == 0)
{
lean_ctor_set_tag(v___x_3636_, 1);
lean_ctor_set(v___x_3636_, 1, v___x_3649_);
lean_ctor_set(v___x_3636_, 0, v___y_3619_);
v___x_3651_ = v___x_3636_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v___y_3619_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v___x_3649_);
v___x_3651_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___y_3654_; uint8_t v___y_3655_; lean_object* v___y_3656_; uint8_t v___y_3657_; 
v___x_3652_ = l_Lean_mkConst(v___x_3646_, v___x_3651_);
v___x_3653_ = l_Lean_mkApp6(v___x_3652_, v_type_3616_, v_fst_3632_, v___x_3622_, v_snd_3634_, v_value_3617_, v_fst_3641_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_3607_, v___x_3653_, v___y_3626_);
v___y_3654_ = _res.v0;
v___y_3655_ = _res.v1;
}
lean_dec(v___y_3654_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_markAsConvGoal(v_snd_3642_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_);
v___y_3656_ = _res.v0;
v___y_3657_ = _res.v1;
}
if (v___y_3657_ == 0)
{
lean_object* v___x_3658_; uint8_t v_tag_3659_; 
v___x_3658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3658_, 0, v___y_3656_);
v_tag_3659_ = 0;
struct lean_results_1 _res = {v___x_3658_, v_tag_3659_};
return _res;
}
else
{
uint8_t v_tag_3660_; 
v_tag_3660_ = 1;
struct lean_results_1 _res = {v___y_3656_, v_tag_3660_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3664_; 
lean_del_object(v___x_3636_);
lean_dec(v_snd_3634_);
lean_dec(v_fst_3633_);
lean_dec(v_fst_3632_);
lean_dec_ref(v___x_3622_);
lean_dec(v___y_3619_);
lean_dec_ref(v_value_3617_);
lean_dec_ref(v_type_3616_);
lean_dec(v_mvarId_3607_);
v_tag_3664_ = 1;
struct lean_results_1 _res = {v___y_3639_, v_tag_3664_};
return _res;
}
}
}
else
{
uint8_t v_tag_3666_; 
lean_dec_ref(v___x_3622_);
lean_dec(v___y_3619_);
lean_dec_ref(v_value_3617_);
lean_dec_ref(v_type_3616_);
lean_dec(v_declName_3615_);
lean_dec(v_mvarId_3607_);
v_tag_3666_ = 1;
struct lean_results_1 _res = {v___y_3629_, v_tag_3666_};
return _res;
}
}
}
else
{
uint8_t v_tag_3675_; 
lean_dec_ref(v_body_3618_);
lean_dec_ref(v_value_3617_);
lean_dec_ref(v_type_3616_);
lean_dec(v_declName_3615_);
lean_dec_ref(v_rhs_3609_);
lean_dec(v_mvarId_3607_);
v_tag_3675_ = 1;
struct lean_results_1 _res = {v___y_3619_, v_tag_3675_};
return _res;
}
}
else
{
lean_object* v___x_3676_; uint8_t v_tag_3677_; 
lean_dec_ref(v_rhs_3609_);
lean_dec_ref(v_lhs_3608_);
lean_dec(v_mvarId_3607_);
v___x_3676_ = lean_box(0);
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f___boxed(lean_object* v_mvarId_3678_, lean_object* v_lhs_3679_, lean_object* v_rhs_3680_, lean_object* v_a_3681_, lean_object* v_a_3682_, lean_object* v_a_3683_, lean_object* v_a_3684_, lean_object* v_a_3685_){
_start:
{
lean_object* v_res_3686_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f(v_mvarId_3678_, v_lhs_3679_, v_rhs_3680_, v_a_3681_, v_a_3682_, v_a_3683_, v_a_3684_);
v_res_3686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3686_, 0, _res.v0);
}
lean_dec(v_a_3684_);
lean_dec_ref(v_a_3683_);
lean_dec(v_a_3682_);
lean_dec_ref(v_a_3681_);
return v_res_3686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0(lean_object* v_body_3688_, lean_object* v_snd_3689_, lean_object* v_b_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_){
_start:
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___y_3698_; uint8_t v___y_3699_; 
v___x_3696_ = lean_expr_instantiate1(v_body_3688_, v_b_3690_);
v___x_3697_ = lean_box(0);
lean_inc_ref(v___x_3696_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v___x_3696_, v___x_3697_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3698_ = _res.v0;
v___y_3699_ = _res.v1;
}
if (v___y_3699_ == 0)
{
lean_object* v_fst_3700_; lean_object* v_snd_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3733_; 
v_fst_3700_ = lean_ctor_get(v___y_3698_, 0);
v_snd_3701_ = lean_ctor_get(v___y_3698_, 1);
v_isSharedCheck_3733_ = !lean_is_exclusive(v___y_3698_);
if (v_isSharedCheck_3733_ == 0)
{
v___x_3703_ = v___y_3698_;
v_isShared_3704_ = v_isSharedCheck_3733_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_snd_3701_);
lean_inc(v_fst_3700_);
lean_dec(v___y_3698_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3733_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___y_3705_; uint8_t v___y_3706_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_3696_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3705_ = _res.v0;
v___y_3706_ = _res.v1;
}
if (v___y_3706_ == 0)
{
lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; uint8_t v___x_3710_; uint8_t v___x_3711_; uint8_t v___x_3712_; lean_object* v___y_3713_; uint8_t v___y_3714_; 
v___x_3707_ = lean_unsigned_to_nat(1u);
v___x_3708_ = lean_mk_empty_array_with_capacity(v___x_3707_);
v___x_3709_ = lean_array_push(v___x_3708_, v_b_3690_);
v___x_3710_ = 0;
v___x_3711_ = 1;
v___x_3712_ = 1;
lean_inc(v_fst_3700_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3709_, v_fst_3700_, v___x_3710_, v___x_3711_, v___x_3710_, v___x_3711_, v___x_3712_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3713_ = _res.v0;
v___y_3714_ = _res.v1;
}
if (v___y_3714_ == 0)
{
lean_object* v___y_3715_; uint8_t v___y_3716_; 
lean_inc(v_snd_3701_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3709_, v_snd_3701_, v___x_3710_, v___x_3711_, v___x_3710_, v___x_3711_, v___x_3712_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3715_ = _res.v0;
v___y_3716_ = _res.v1;
}
if (v___y_3716_ == 0)
{
lean_object* v___y_3717_; uint8_t v___y_3718_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_3709_, v_fst_3700_, v___x_3710_, v___x_3711_, v___x_3711_, v___x_3712_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3717_ = _res.v0;
v___y_3718_ = _res.v1;
}
lean_dec_ref(v___x_3709_);
if (v___y_3718_ == 0)
{
lean_object* v___x_3719_; lean_object* v___y_3720_; uint8_t v___y_3721_; 
v___x_3719_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_resolveRhs(v___x_3719_, v_snd_3689_, v___y_3717_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v___y_3720_ = _res.v0;
v___y_3721_ = _res.v1;
}
if (v___y_3721_ == 0)
{
lean_object* v___x_3723_; 
lean_dec(v___y_3720_);
if (v_isShared_3704_ == 0)
{
lean_ctor_set(v___x_3703_, 0, v___y_3705_);
v___x_3723_ = v___x_3703_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3727_; 
v_reuseFailAlloc_3727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3727_, 0, v___y_3705_);
lean_ctor_set(v_reuseFailAlloc_3727_, 1, v_snd_3701_);
v___x_3723_ = v_reuseFailAlloc_3727_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; uint8_t v_tag_3726_; 
v___x_3724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3724_, 0, v___y_3715_);
lean_ctor_set(v___x_3724_, 1, v___x_3723_);
v___x_3725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3725_, 0, v___y_3713_);
lean_ctor_set(v___x_3725_, 1, v___x_3724_);
v_tag_3726_ = 0;
struct lean_results_1 _res = {v___x_3725_, v_tag_3726_};
return _res;
}
}
else
{
uint8_t v_tag_3728_; 
lean_dec(v___y_3715_);
lean_dec(v___y_3713_);
lean_dec(v___y_3705_);
lean_del_object(v___x_3703_);
lean_dec(v_snd_3701_);
v_tag_3728_ = 1;
struct lean_results_1 _res = {v___y_3720_, v_tag_3728_};
return _res;
}
}
else
{
uint8_t v_tag_3729_; 
lean_dec(v___y_3715_);
lean_dec(v___y_3713_);
lean_dec(v___y_3705_);
lean_del_object(v___x_3703_);
lean_dec(v_snd_3701_);
lean_dec_ref(v_snd_3689_);
v_tag_3729_ = 1;
struct lean_results_1 _res = {v___y_3717_, v_tag_3729_};
return _res;
}
}
else
{
uint8_t v_tag_3730_; 
lean_dec(v___y_3713_);
lean_dec_ref(v___x_3709_);
lean_dec(v___y_3705_);
lean_del_object(v___x_3703_);
lean_dec(v_snd_3701_);
lean_dec(v_fst_3700_);
lean_dec_ref(v_snd_3689_);
v_tag_3730_ = 1;
struct lean_results_1 _res = {v___y_3715_, v_tag_3730_};
return _res;
}
}
else
{
uint8_t v_tag_3731_; 
lean_dec_ref(v___x_3709_);
lean_dec(v___y_3705_);
lean_del_object(v___x_3703_);
lean_dec(v_snd_3701_);
lean_dec(v_fst_3700_);
lean_dec_ref(v_snd_3689_);
v_tag_3731_ = 1;
struct lean_results_1 _res = {v___y_3713_, v_tag_3731_};
return _res;
}
}
else
{
uint8_t v_tag_3732_; 
lean_del_object(v___x_3703_);
lean_dec(v_snd_3701_);
lean_dec(v_fst_3700_);
lean_dec_ref(v_b_3690_);
lean_dec_ref(v_snd_3689_);
v_tag_3732_ = 1;
struct lean_results_1 _res = {v___y_3705_, v_tag_3732_};
return _res;
}
}
}
else
{
uint8_t v_tag_3734_; 
lean_dec_ref(v___x_3696_);
lean_dec_ref(v_b_3690_);
lean_dec_ref(v_snd_3689_);
v_tag_3734_ = 1;
struct lean_results_1 _res = {v___y_3698_, v_tag_3734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___boxed(lean_object* v_body_3735_, lean_object* v_snd_3736_, lean_object* v_b_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_){
_start:
{
lean_object* v_res_3743_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0(v_body_3735_, v_snd_3736_, v_b_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_);
v_res_3743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3743_, 0, _res.v0);
}
lean_dec(v___y_3741_);
lean_dec_ref(v___y_3740_);
lean_dec(v___y_3739_);
lean_dec_ref(v___y_3738_);
lean_dec_ref(v_body_3735_);
return v_res_3743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0(lean_object* v_body_3744_, lean_object* v_snd_3745_, lean_object* v_name_3746_, uint8_t v_bi_3747_, lean_object* v_type_3748_, uint8_t v_kind_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_){
_start:
{
lean_object* v___f_3755_; lean_object* v___y_3756_; uint8_t v___y_3757_; 
v___f_3755_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3755_, 0, v_body_3744_);
lean_closure_set(v___f_3755_, 1, v_snd_3745_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3746_, v_bi_3747_, v_type_3748_, v___f_3755_, v_kind_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_);
v___y_3756_ = _res.v0;
v___y_3757_ = _res.v1;
}
if (v___y_3757_ == 0)
{
uint8_t v_tag_3758_; 
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___y_3756_, v_tag_3758_};
return _res;
}
else
{
uint8_t v_tag_3759_; 
v_tag_3759_ = 1;
struct lean_results_1 _res = {v___y_3756_, v_tag_3759_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___boxed(lean_object* v_body_3760_, lean_object* v_snd_3761_, lean_object* v_name_3762_, lean_object* v_bi_3763_, lean_object* v_type_3764_, lean_object* v_kind_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_){
_start:
{
uint8_t v_bi_boxed_3771_; uint8_t v_kind_boxed_3772_; lean_object* v_res_3773_; 
v_bi_boxed_3771_ = lean_unbox(v_bi_3763_);
v_kind_boxed_3772_ = lean_unbox(v_kind_3765_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0(v_body_3760_, v_snd_3761_, v_name_3762_, v_bi_boxed_3771_, v_type_3764_, v_kind_boxed_3772_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_);
v_res_3773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3773_, 0, _res.v0);
}
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
lean_dec(v___y_3767_);
lean_dec_ref(v___y_3766_);
return v_res_3773_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3775_; lean_object* v___x_3776_; 
v___x_3775_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__0));
v___x_3776_ = l_Lean_stringToMessageData(v___x_3775_);
return v___x_3776_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5(void){
_start:
{
lean_object* v___x_3781_; lean_object* v___x_3782_; 
v___x_3781_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__4));
v___x_3782_ = l_Lean_stringToMessageData(v___x_3781_);
return v___x_3782_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; 
v___x_3784_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__6));
v___x_3785_ = l_Lean_stringToMessageData(v___x_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0(lean_object* v_mvarId_3786_, lean_object* v_userName_x3f_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_){
_start:
{
lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; uint8_t v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3841_; uint8_t v___y_3842_; 
lean_inc(v_mvarId_3786_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhsRhsCore(v_mvarId_3786_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3841_ = _res.v0;
v___y_3842_ = _res.v1;
}
if (v___y_3842_ == 0)
{
lean_object* v_fst_3843_; lean_object* v_snd_3844_; lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3928_; 
v_fst_3843_ = lean_ctor_get(v___y_3841_, 0);
v_snd_3844_ = lean_ctor_get(v___y_3841_, 1);
v_isSharedCheck_3928_ = !lean_is_exclusive(v___y_3841_);
if (v_isSharedCheck_3928_ == 0)
{
v___x_3846_ = v___y_3841_;
v_isShared_3847_ = v_isSharedCheck_3928_;
goto v_resetjp_3845_;
}
else
{
lean_inc(v_snd_3844_);
lean_inc(v_fst_3843_);
lean_dec(v___y_3841_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3928_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
lean_object* v___y_3848_; uint8_t v___y_3849_; lean_object* v___x_3850_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Conv_congr_spec__0___redArg(v_fst_3843_, v___y_3789_);
v___y_3848_ = _res.v0;
v___y_3849_ = _res.v1;
}
v___x_3850_ = l_Lean_Expr_cleanupAnnotations(v___y_3848_);
lean_dec(v___y_3848_);
if (lean_ptr_tag(v___x_3850_) == 7)
{
lean_object* v_binderName_3851_; lean_object* v_binderType_3852_; lean_object* v_body_3853_; uint8_t v_binderInfo_3854_; lean_object* v___y_3855_; uint8_t v___y_3856_; 
lean_del_object(v___x_3846_);
v_binderName_3851_ = lean_ctor_get(v___x_3850_, 0);
lean_inc(v_binderName_3851_);
v_binderType_3852_ = lean_ctor_get(v___x_3850_, 1);
lean_inc_ref_n(v_binderType_3852_, 2);
v_body_3853_ = lean_ctor_get(v___x_3850_, 2);
lean_inc_ref(v_body_3853_);
v_binderInfo_3854_ = lean_ctor_get_uint8(v___x_3850_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___x_3850_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_3852_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3855_ = _res.v0;
v___y_3856_ = _res.v1;
}
if (v___y_3856_ == 0)
{
lean_object* v___x_3857_; lean_object* v_userName_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; 
lean_inc_ref(v_body_3853_);
lean_inc_ref(v_binderType_3852_);
lean_inc(v_binderName_3851_);
v___x_3857_ = l_Lean_Expr_lam___override(v_binderName_3851_, v_binderType_3852_, v_body_3853_, v_binderInfo_3854_);
if (lean_obj_tag(v_userName_x3f_3787_) == 1)
{
lean_object* v_val_3897_; 
lean_dec(v_binderName_3851_);
v_val_3897_ = lean_ctor_get(v_userName_x3f_3787_, 0);
lean_inc(v_val_3897_);
lean_dec_ref_known(v_userName_x3f_3787_, 1);
v_userName_3859_ = v_val_3897_;
v___y_3860_ = v___y_3788_;
v___y_3861_ = v___y_3789_;
v___y_3862_ = v___y_3790_;
v___y_3863_ = v___y_3791_;
goto v___jp_3858_;
}
else
{
lean_object* v___y_3898_; uint8_t v___y_3899_; 
lean_dec(v_userName_x3f_3787_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTactic___redArg(v_binderName_3851_, v___y_3788_, v___y_3790_, v___y_3791_);
v___y_3898_ = _res.v0;
v___y_3899_ = _res.v1;
}
if (v___y_3899_ == 0)
{
v_userName_3859_ = v___y_3898_;
v___y_3860_ = v___y_3788_;
v___y_3861_ = v___y_3789_;
v___y_3862_ = v___y_3790_;
v___y_3863_ = v___y_3791_;
goto v___jp_3858_;
}
else
{
uint8_t v_tag_3900_; 
lean_dec_ref(v___x_3857_);
lean_dec(v___y_3855_);
lean_dec_ref(v_body_3853_);
lean_dec_ref(v_binderType_3852_);
lean_dec(v_snd_3844_);
lean_dec(v_mvarId_3786_);
v_tag_3900_ = 1;
struct lean_results_1 _res = {v___y_3898_, v_tag_3900_};
return _res;
}
}
v___jp_3858_:
{
uint8_t v___x_3864_; lean_object* v___y_3865_; uint8_t v___y_3866_; 
v___x_3864_ = 0;
lean_inc_ref(v_binderType_3852_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0(v_body_3853_, v_snd_3844_, v_userName_3859_, v_binderInfo_3854_, v_binderType_3852_, v___x_3864_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
if (v___y_3866_ == 0)
{
lean_object* v_snd_3867_; lean_object* v_snd_3868_; lean_object* v_fst_3869_; lean_object* v_fst_3870_; lean_object* v___x_3872_; uint8_t v_isShared_3873_; uint8_t v_isSharedCheck_3894_; 
v_snd_3867_ = lean_ctor_get(v___y_3865_, 1);
lean_inc(v_snd_3867_);
v_snd_3868_ = lean_ctor_get(v_snd_3867_, 1);
lean_inc(v_snd_3868_);
v_fst_3869_ = lean_ctor_get(v___y_3865_, 0);
lean_inc(v_fst_3869_);
lean_dec(v___y_3865_);
v_fst_3870_ = lean_ctor_get(v_snd_3867_, 0);
v_isSharedCheck_3894_ = !lean_is_exclusive(v_snd_3867_);
if (v_isSharedCheck_3894_ == 0)
{
lean_object* v_unused_3895_; 
v_unused_3895_ = lean_ctor_get(v_snd_3867_, 1);
lean_dec(v_unused_3895_);
v___x_3872_ = v_snd_3867_;
v_isShared_3873_ = v_isSharedCheck_3894_;
goto v_resetjp_3871_;
}
else
{
lean_inc(v_fst_3870_);
lean_dec(v_snd_3867_);
v___x_3872_ = lean_box(0);
v_isShared_3873_ = v_isSharedCheck_3894_;
goto v_resetjp_3871_;
}
v_resetjp_3871_:
{
lean_object* v_fst_3874_; lean_object* v_snd_3875_; lean_object* v___x_3877_; uint8_t v_isShared_3878_; uint8_t v_isSharedCheck_3893_; 
v_fst_3874_ = lean_ctor_get(v_snd_3868_, 0);
v_snd_3875_ = lean_ctor_get(v_snd_3868_, 1);
v_isSharedCheck_3893_ = !lean_is_exclusive(v_snd_3868_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3877_ = v_snd_3868_;
v_isShared_3878_ = v_isSharedCheck_3893_;
goto v_resetjp_3876_;
}
else
{
lean_inc(v_snd_3875_);
lean_inc(v_fst_3874_);
lean_dec(v_snd_3868_);
v___x_3877_ = lean_box(0);
v_isShared_3878_ = v_isSharedCheck_3893_;
goto v_resetjp_3876_;
}
v_resetjp_3876_:
{
lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3882_; 
v___x_3879_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_congrArgForall___lam__0___closed__1));
v___x_3880_ = lean_box(0);
if (v_isShared_3878_ == 0)
{
lean_ctor_set_tag(v___x_3877_, 1);
lean_ctor_set(v___x_3877_, 1, v___x_3880_);
v___x_3882_ = v___x_3877_;
goto v_reusejp_3881_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v_fst_3874_);
lean_ctor_set(v_reuseFailAlloc_3892_, 1, v___x_3880_);
v___x_3882_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3881_;
}
v_reusejp_3881_:
{
lean_object* v___x_3884_; 
if (v_isShared_3873_ == 0)
{
lean_ctor_set_tag(v___x_3872_, 1);
lean_ctor_set(v___x_3872_, 1, v___x_3882_);
lean_ctor_set(v___x_3872_, 0, v___y_3855_);
v___x_3884_ = v___x_3872_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3891_; 
v_reuseFailAlloc_3891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3891_, 0, v___y_3855_);
lean_ctor_set(v_reuseFailAlloc_3891_, 1, v___x_3882_);
v___x_3884_ = v_reuseFailAlloc_3891_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___y_3887_; uint8_t v___y_3888_; lean_object* v___x_3889_; uint8_t v_tag_3890_; 
v___x_3885_ = l_Lean_mkConst(v___x_3879_, v___x_3884_);
v___x_3886_ = l_Lean_mkApp4(v___x_3885_, v_binderType_3852_, v___x_3857_, v_fst_3869_, v_fst_3870_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_congr_spec__1___redArg(v_mvarId_3786_, v___x_3886_, v___y_3861_);
v___y_3887_ = _res.v0;
v___y_3888_ = _res.v1;
}
lean_dec(v___y_3887_);
v___x_3889_ = l_Lean_Expr_mvarId_x21(v_snd_3875_);
lean_dec(v_snd_3875_);
v_tag_3890_ = 0;
struct lean_results_1 _res = {v___x_3889_, v_tag_3890_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3896_; 
lean_dec_ref(v___x_3857_);
lean_dec(v___y_3855_);
lean_dec_ref(v_binderType_3852_);
lean_dec(v_mvarId_3786_);
v_tag_3896_ = 1;
struct lean_results_1 _res = {v___y_3865_, v_tag_3896_};
return _res;
}
}
}
else
{
uint8_t v_tag_3901_; 
lean_dec_ref(v_body_3853_);
lean_dec_ref(v_binderType_3852_);
lean_dec(v_binderName_3851_);
lean_dec(v_snd_3844_);
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_tag_3901_ = 1;
struct lean_results_1 _res = {v___y_3855_, v_tag_3901_};
return _res;
}
}
else
{
lean_object* v___y_3902_; uint8_t v___y_3903_; 
lean_inc_ref(v___x_3850_);
lean_inc(v_mvarId_3786_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_extLetBodyCongr_x3f(v_mvarId_3786_, v___x_3850_, v_snd_3844_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3902_ = _res.v0;
v___y_3903_ = _res.v1;
}
if (v___y_3903_ == 0)
{
if (lean_obj_tag(v___y_3902_) == 1)
{
lean_object* v_val_3904_; uint8_t v_tag_3905_; 
lean_dec_ref(v___x_3850_);
lean_del_object(v___x_3846_);
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_val_3904_ = lean_ctor_get(v___y_3902_, 0);
lean_inc(v_val_3904_);
lean_dec_ref_known(v___y_3902_, 1);
v_tag_3905_ = 0;
struct lean_results_1 _res = {v_val_3904_, v_tag_3905_};
return _res;
}
else
{
lean_object* v___x_3906_; 
lean_dec(v___y_3902_);
lean_inc_ref(v___x_3850_);
v___x_3906_ = lean_infer_type(v___x_3850_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
if (lean_ptr_tag(v___x_3906_) == 0)
{
lean_object* v_a_3907_; lean_object* v___y_3908_; uint8_t v___y_3909_; 
v_a_3907_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_a_3907_);
lean_dec_ref_known(v___x_3906_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_3907_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3908_ = _res.v0;
v___y_3909_ = _res.v1;
}
if (v___y_3909_ == 0)
{
uint8_t v___x_3910_; 
v___x_3910_ = l_Lean_Expr_isForall(v___y_3908_);
if (v___x_3910_ == 0)
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3915_; 
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v___x_3911_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__5);
v___x_3912_ = l_Lean_MessageData_ofExpr(v___x_3850_);
v___x_3913_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__7);
if (v_isShared_3847_ == 0)
{
lean_ctor_set_tag(v___x_3846_, 8);
lean_ctor_set(v___x_3846_, 1, v___x_3913_);
lean_ctor_set(v___x_3846_, 0, v___x_3912_);
v___x_3915_ = v___x_3846_;
goto v_reusejp_3914_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v___x_3912_);
lean_ctor_set(v_reuseFailAlloc_3923_, 1, v___x_3913_);
v___x_3915_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3914_;
}
v_reusejp_3914_:
{
lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___y_3920_; uint8_t v___y_3921_; uint8_t v_tag_3922_; 
v___x_3916_ = l_Lean_MessageData_ofExpr(v___y_3908_);
v___x_3917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3915_);
lean_ctor_set(v___x_3917_, 1, v___x_3916_);
v___x_3918_ = l_Lean_indentD(v___x_3917_);
v___x_3919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3911_);
lean_ctor_set(v___x_3919_, 1, v___x_3918_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_3919_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3920_ = _res.v0;
v___y_3921_ = _res.v1;
}
v_tag_3922_ = 1;
struct lean_results_1 _res = {v___y_3920_, v_tag_3922_};
return _res;
}
}
else
{
lean_dec(v___y_3908_);
lean_dec_ref(v___x_3850_);
lean_del_object(v___x_3846_);
goto v___jp_3816_;
}
}
else
{
uint8_t v_tag_3924_; 
lean_dec_ref(v___x_3850_);
lean_del_object(v___x_3846_);
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_tag_3924_ = 1;
struct lean_results_1 _res = {v___y_3908_, v_tag_3924_};
return _res;
}
}
else
{
lean_object* v_a_3925_; uint8_t v_tag_3926_; 
lean_dec_ref(v___x_3850_);
lean_del_object(v___x_3846_);
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_a_3925_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_a_3925_);
lean_dec_ref_known(v___x_3906_, 1);
v_tag_3926_ = 1;
struct lean_results_1 _res = {v_a_3925_, v_tag_3926_};
return _res;
}
}
}
else
{
uint8_t v_tag_3927_; 
lean_dec_ref(v___x_3850_);
lean_del_object(v___x_3846_);
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_tag_3927_ = 1;
struct lean_results_1 _res = {v___y_3902_, v_tag_3927_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3929_; 
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_tag_3929_ = 1;
struct lean_results_1 _res = {v___y_3841_, v_tag_3929_};
return _res;
}
v___jp_3793_:
{
lean_object* v___x_3798_; 
v___x_3798_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1, &l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies_spec__0___redArg(v___x_3798_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
}
v___jp_3801_:
{
lean_object* v___x_3809_; lean_object* v___y_3810_; uint8_t v___y_3811_; 
v___x_3809_ = lean_unsigned_to_nat(1u);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___y_3804_, v___x_3809_, v___y_3808_, v___y_3807_, v___y_3807_, v___y_3805_, v___y_3802_, v___y_3806_, v___y_3803_);
v___y_3810_ = _res.v0;
v___y_3811_ = _res.v1;
}
if (v___y_3811_ == 0)
{
lean_object* v_snd_3812_; 
v_snd_3812_ = lean_ctor_get(v___y_3810_, 1);
lean_inc(v_snd_3812_);
lean_dec(v___y_3810_);
return l_Lean_Elab_Tactic_Conv_markAsConvGoal(v_snd_3812_, v___y_3805_, v___y_3802_, v___y_3806_, v___y_3803_);
}
else
{
uint8_t v_tag_3815_; 
v_tag_3815_ = 1;
struct lean_results_1 _res = {v___y_3810_, v_tag_3815_};
return _res;
}
}
v___jp_3816_:
{
lean_object* v___x_3817_; lean_object* v___y_3818_; uint8_t v___y_3819_; 
v___x_3817_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___x_3817_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3818_ = _res.v0;
v___y_3819_ = _res.v1;
}
if (v___y_3819_ == 0)
{
uint8_t v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___y_3823_; uint8_t v___y_3824_; 
v___x_3820_ = 0;
v___x_3821_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_congrImplies___closed__4));
v___x_3822_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_3786_, v___y_3818_, v___x_3821_, v___x_3822_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
v___y_3823_ = _res.v0;
v___y_3824_ = _res.v1;
}
if (v___y_3824_ == 0)
{
if (lean_obj_tag(v___y_3823_) == 1)
{
lean_object* v_tail_3825_; 
v_tail_3825_ = lean_ctor_get(v___y_3823_, 1);
if (lean_obj_tag(v_tail_3825_) == 0)
{
if (lean_obj_tag(v_userName_x3f_3787_) == 1)
{
lean_object* v_head_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3835_; 
v_head_3826_ = lean_ctor_get(v___y_3823_, 0);
v_isSharedCheck_3835_ = !lean_is_exclusive(v___y_3823_);
if (v_isSharedCheck_3835_ == 0)
{
lean_object* v_unused_3836_; 
v_unused_3836_ = lean_ctor_get(v___y_3823_, 1);
lean_dec(v_unused_3836_);
v___x_3828_ = v___y_3823_;
v_isShared_3829_ = v_isSharedCheck_3835_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_head_3826_);
lean_dec(v___y_3823_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3835_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v_val_3830_; lean_object* v___x_3831_; lean_object* v___x_3833_; 
v_val_3830_ = lean_ctor_get(v_userName_x3f_3787_, 0);
lean_inc(v_val_3830_);
lean_dec_ref_known(v_userName_x3f_3787_, 1);
v___x_3831_ = lean_box(0);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 1, v___x_3831_);
lean_ctor_set(v___x_3828_, 0, v_val_3830_);
v___x_3833_ = v___x_3828_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v_val_3830_);
lean_ctor_set(v_reuseFailAlloc_3834_, 1, v___x_3831_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
v___y_3802_ = v___y_3789_;
v___y_3803_ = v___y_3791_;
v___y_3804_ = v_head_3826_;
v___y_3805_ = v___y_3788_;
v___y_3806_ = v___y_3790_;
v___y_3807_ = v___x_3820_;
v___y_3808_ = v___x_3833_;
goto v___jp_3801_;
}
}
}
else
{
lean_object* v_head_3837_; lean_object* v___x_3838_; 
lean_dec(v_userName_x3f_3787_);
v_head_3837_ = lean_ctor_get(v___y_3823_, 0);
lean_inc(v_head_3837_);
lean_dec_ref_known(v___y_3823_, 2);
v___x_3838_ = lean_box(0);
v___y_3802_ = v___y_3789_;
v___y_3803_ = v___y_3791_;
v___y_3804_ = v_head_3837_;
v___y_3805_ = v___y_3788_;
v___y_3806_ = v___y_3790_;
v___y_3807_ = v___x_3820_;
v___y_3808_ = v___x_3838_;
goto v___jp_3801_;
}
}
else
{
lean_dec_ref_known(v___y_3823_, 2);
lean_dec(v_userName_x3f_3787_);
v___y_3794_ = v___y_3788_;
v___y_3795_ = v___y_3789_;
v___y_3796_ = v___y_3790_;
v___y_3797_ = v___y_3791_;
goto v___jp_3793_;
}
}
else
{
lean_dec(v___y_3823_);
lean_dec(v_userName_x3f_3787_);
v___y_3794_ = v___y_3788_;
v___y_3795_ = v___y_3789_;
v___y_3796_ = v___y_3790_;
v___y_3797_ = v___y_3791_;
goto v___jp_3793_;
}
}
else
{
uint8_t v_tag_3839_; 
lean_dec(v_userName_x3f_3787_);
v_tag_3839_ = 1;
struct lean_results_1 _res = {v___y_3823_, v_tag_3839_};
return _res;
}
}
else
{
uint8_t v_tag_3840_; 
lean_dec(v_userName_x3f_3787_);
lean_dec(v_mvarId_3786_);
v_tag_3840_ = 1;
struct lean_results_1 _res = {v___y_3818_, v_tag_3840_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___boxed(lean_object* v_mvarId_3930_, lean_object* v_userName_x3f_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
lean_object* v_res_3937_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0(v_mvarId_3930_, v_userName_x3f_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_);
v_res_3937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3937_, 0, _res.v0);
}
lean_dec(v___y_3935_);
lean_dec_ref(v___y_3934_);
lean_dec(v___y_3933_);
lean_dec_ref(v___y_3932_);
return v_res_3937_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore(lean_object* v_mvarId_3938_, lean_object* v_userName_x3f_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_){
_start:
{
lean_object* v___f_3945_; 
lean_inc(v_mvarId_3938_);
v___f_3945_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3945_, 0, v_mvarId_3938_);
lean_closure_set(v___f_3945_, 1, v_userName_x3f_3939_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Conv_congr_spec__3___redArg(v_mvarId_3938_, v___f_3945_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore___boxed(lean_object* v_mvarId_3948_, lean_object* v_userName_x3f_3949_, lean_object* v_a_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_){
_start:
{
lean_object* v_res_3955_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore(v_mvarId_3948_, v_userName_x3f_3949_, v_a_3950_, v_a_3951_, v_a_3952_, v_a_3953_);
v_res_3955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3955_, 0, _res.v0);
}
lean_dec(v_a_3953_);
lean_dec_ref(v_a_3952_);
lean_dec(v_a_3951_);
lean_dec_ref(v_a_3950_);
return v_res_3955_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(lean_object* v_userName_x3f_3956_, lean_object* v_a_3957_, lean_object* v_a_3958_, lean_object* v_a_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_){
_start:
{
lean_object* v___y_3963_; uint8_t v___y_3964_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_);
v___y_3963_ = _res.v0;
v___y_3964_ = _res.v1;
}
if (v___y_3964_ == 0)
{
lean_object* v___y_3965_; uint8_t v___y_3966_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore(v___y_3963_, v_userName_x3f_3956_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_);
v___y_3965_ = _res.v0;
v___y_3966_ = _res.v1;
}
if (v___y_3966_ == 0)
{
lean_object* v___x_3967_; lean_object* v___x_3968_; 
v___x_3967_ = lean_box(0);
v___x_3968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3968_, 0, v___y_3965_);
lean_ctor_set(v___x_3968_, 1, v___x_3967_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_3968_, v_a_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_);
}
else
{
uint8_t v_tag_3971_; 
v_tag_3971_ = 1;
struct lean_results_1 _res = {v___y_3965_, v_tag_3971_};
return _res;
}
}
else
{
uint8_t v_tag_3972_; 
lean_dec(v_userName_x3f_3956_);
v_tag_3972_ = 1;
struct lean_results_1 _res = {v___y_3963_, v_tag_3972_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg___boxed(lean_object* v_userName_x3f_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v_res_3980_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(v_userName_x3f_3973_, v_a_3974_, v_a_3975_, v_a_3976_, v_a_3977_, v_a_3978_);
v_res_3980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3980_, 0, _res.v0);
}
lean_dec(v_a_3978_);
lean_dec_ref(v_a_3977_);
lean_dec(v_a_3976_);
lean_dec_ref(v_a_3975_);
lean_dec(v_a_3974_);
return v_res_3980_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext(lean_object* v_userName_x3f_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_, lean_object* v_a_3986_, lean_object* v_a_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_){
_start:
{
return l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(v_userName_x3f_3981_, v_a_3983_, v_a_3986_, v_a_3987_, v_a_3988_, v_a_3989_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___boxed(lean_object* v_userName_x3f_3993_, lean_object* v_a_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_){
_start:
{
lean_object* v_res_4003_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext(v_userName_x3f_3993_, v_a_3994_, v_a_3995_, v_a_3996_, v_a_3997_, v_a_3998_, v_a_3999_, v_a_4000_, v_a_4001_);
v_res_4003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4003_, 0, _res.v0);
}
lean_dec(v_a_4001_);
lean_dec_ref(v_a_4000_);
lean_dec(v_a_3999_);
lean_dec_ref(v_a_3998_);
lean_dec(v_a_3997_);
lean_dec_ref(v_a_3996_);
lean_dec(v_a_3995_);
lean_dec_ref(v_a_3994_);
return v_res_4003_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg(lean_object* v_as_4011_, size_t v_sz_4012_, size_t v_i_4013_, lean_object* v_b_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_){
_start:
{
uint8_t v___x_4021_; 
v___x_4021_ = lean_usize_dec_lt(v_i_4013_, v_sz_4012_);
if (v___x_4021_ == 0)
{
uint8_t v_tag_4022_; 
v_tag_4022_ = 0;
struct lean_results_1 _res = {v_b_4014_, v_tag_4022_};
return _res;
}
else
{
lean_object* v___x_4023_; lean_object* v_a_4024_; lean_object* v___y_4026_; lean_object* v___x_4042_; uint8_t v___x_4043_; 
v___x_4023_ = lean_box(0);
v_a_4024_ = lean_array_uget_borrowed(v_as_4011_, v_i_4013_);
v___x_4042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__1));
lean_inc(v_a_4024_);
v___x_4043_ = l_Lean_Syntax_isOfKind(v_a_4024_, v___x_4042_);
if (v___x_4043_ == 0)
{
lean_object* v___x_4044_; 
v___x_4044_ = lean_box(0);
v___y_4026_ = v___x_4044_;
goto v___jp_4025_;
}
else
{
lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; uint8_t v___x_4048_; 
v___x_4045_ = lean_unsigned_to_nat(0u);
v___x_4046_ = l_Lean_Syntax_getArg(v_a_4024_, v___x_4045_);
v___x_4047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__3));
lean_inc(v___x_4046_);
v___x_4048_ = l_Lean_Syntax_isOfKind(v___x_4046_, v___x_4047_);
if (v___x_4048_ == 0)
{
lean_object* v___x_4049_; 
lean_dec(v___x_4046_);
v___x_4049_ = lean_box(0);
v___y_4026_ = v___x_4049_;
goto v___jp_4025_;
}
else
{
lean_object* v___x_4050_; lean_object* v___x_4051_; 
v___x_4050_ = l_Lean_TSyntax_getId(v___x_4046_);
lean_dec(v___x_4046_);
v___x_4051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4051_, 0, v___x_4050_);
v___y_4026_ = v___x_4051_;
goto v___jp_4025_;
}
}
v___jp_4025_:
{
lean_object* v_toCold_4027_; lean_object* v_currRecDepth_4028_; lean_object* v_ref_4029_; uint16_t v_optionFlags_4030_; uint8_t v_suppressElabErrors_4031_; uint8_t v_checkDeprecated_4032_; uint8_t v_isRecordingDeps_4033_; lean_object* v_ref_4034_; lean_object* v___x_4035_; lean_object* v___y_4036_; uint8_t v___y_4037_; 
v_toCold_4027_ = lean_ctor_get(v___y_4018_, 0);
v_currRecDepth_4028_ = lean_ctor_get(v___y_4018_, 1);
v_ref_4029_ = lean_ctor_get(v___y_4018_, 2);
v_optionFlags_4030_ = lean_ctor_get_uint16(v___y_4018_, sizeof(void*)*3);
v_suppressElabErrors_4031_ = lean_ctor_get_uint8(v___y_4018_, sizeof(void*)*3 + 2);
v_checkDeprecated_4032_ = lean_ctor_get_uint8(v___y_4018_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4033_ = lean_ctor_get_uint8(v___y_4018_, sizeof(void*)*3 + 4);
v_ref_4034_ = l_Lean_replaceRef(v_a_4024_, v_ref_4029_);
lean_inc(v_currRecDepth_4028_);
lean_inc_ref(v_toCold_4027_);
v___x_4035_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4035_, 0, v_toCold_4027_);
lean_ctor_set(v___x_4035_, 1, v_currRecDepth_4028_);
lean_ctor_set(v___x_4035_, 2, v_ref_4034_);
lean_ctor_set_uint16(v___x_4035_, sizeof(void*)*3, v_optionFlags_4030_);
lean_ctor_set_uint8(v___x_4035_, sizeof(void*)*3 + 2, v_suppressElabErrors_4031_);
lean_ctor_set_uint8(v___x_4035_, sizeof(void*)*3 + 3, v_checkDeprecated_4032_);
lean_ctor_set_uint8(v___x_4035_, sizeof(void*)*3 + 4, v_isRecordingDeps_4033_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(v___y_4026_, v___y_4015_, v___y_4016_, v___y_4017_, v___x_4035_, v___y_4019_);
v___y_4036_ = _res.v0;
v___y_4037_ = _res.v1;
}
lean_dec_ref_known(v___x_4035_, 3);
if (v___y_4037_ == 0)
{
size_t v___x_4038_; size_t v___x_4039_; 
lean_dec(v___y_4036_);
v___x_4038_ = ((size_t)1ULL);
v___x_4039_ = lean_usize_add(v_i_4013_, v___x_4038_);
v_i_4013_ = v___x_4039_;
v_b_4014_ = v___x_4023_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4036_, v___y_4037_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___boxed(lean_object* v_as_4052_, lean_object* v_sz_4053_, lean_object* v_i_4054_, lean_object* v_b_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_){
_start:
{
size_t v_sz_boxed_4062_; size_t v_i_boxed_4063_; lean_object* v_res_4064_; 
v_sz_boxed_4062_ = lean_unbox_usize(v_sz_4053_);
lean_dec(v_sz_4053_);
v_i_boxed_4063_ = lean_unbox_usize(v_i_4054_);
lean_dec(v_i_4054_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg(v_as_4052_, v_sz_boxed_4062_, v_i_boxed_4063_, v_b_4055_, v___y_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_);
v_res_4064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4064_, 0, _res.v0);
}
lean_dec(v___y_4060_);
lean_dec_ref(v___y_4059_);
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
lean_dec(v___y_4056_);
lean_dec_ref(v_as_4052_);
return v_res_4064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalExt(lean_object* v_stx_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_){
_start:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v_ids_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; uint8_t v___x_4080_; 
v___x_4075_ = lean_unsigned_to_nat(1u);
v___x_4076_ = l_Lean_Syntax_getArg(v_stx_4065_, v___x_4075_);
v_ids_4077_ = l_Lean_Syntax_getArgs(v___x_4076_);
lean_dec(v___x_4076_);
v___x_4078_ = lean_array_get_size(v_ids_4077_);
v___x_4079_ = lean_unsigned_to_nat(0u);
v___x_4080_ = lean_nat_dec_eq(v___x_4078_, v___x_4079_);
if (v___x_4080_ == 0)
{
lean_object* v___x_4081_; size_t v_sz_4082_; size_t v___x_4083_; lean_object* v___y_4084_; uint8_t v___y_4085_; 
v___x_4081_ = lean_box(0);
v_sz_4082_ = lean_array_size(v_ids_4077_);
v___x_4083_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg(v_ids_4077_, v_sz_4082_, v___x_4083_, v___x_4081_, v_a_4067_, v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_);
v___y_4084_ = _res.v0;
v___y_4085_ = _res.v1;
}
lean_dec_ref(v_ids_4077_);
if (v___y_4085_ == 0)
{
uint8_t v_tag_4086_; 
lean_dec(v___y_4084_);
v_tag_4086_ = 0;
struct lean_results_1 _res = {v___x_4081_, v_tag_4086_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4084_, v___y_4085_};
return _res;
}
}
else
{
lean_object* v___x_4087_; 
lean_dec_ref(v_ids_4077_);
v___x_4087_ = lean_box(0);
return l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_ext___redArg(v___x_4087_, v_a_4067_, v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalExt___boxed(lean_object* v_stx_4090_, lean_object* v_a_4091_, lean_object* v_a_4092_, lean_object* v_a_4093_, lean_object* v_a_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_, lean_object* v_a_4097_, lean_object* v_a_4098_, lean_object* v_a_4099_){
_start:
{
lean_object* v_res_4100_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalExt(v_stx_4090_, v_a_4091_, v_a_4092_, v_a_4093_, v_a_4094_, v_a_4095_, v_a_4096_, v_a_4097_, v_a_4098_);
v_res_4100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4100_, 0, _res.v0);
}
lean_dec(v_a_4098_);
lean_dec_ref(v_a_4097_);
lean_dec(v_a_4096_);
lean_dec_ref(v_a_4095_);
lean_dec(v_a_4094_);
lean_dec_ref(v_a_4093_);
lean_dec(v_a_4092_);
lean_dec_ref(v_a_4091_);
lean_dec(v_stx_4090_);
return v_res_4100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0(lean_object* v_as_4101_, size_t v_sz_4102_, size_t v_i_4103_, lean_object* v_b_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg(v_as_4101_, v_sz_4102_, v_i_4103_, v_b_4104_, v___y_4106_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___boxed(lean_object* v_as_4116_, lean_object* v_sz_4117_, lean_object* v_i_4118_, lean_object* v_b_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_){
_start:
{
size_t v_sz_boxed_4129_; size_t v_i_boxed_4130_; lean_object* v_res_4131_; 
v_sz_boxed_4129_ = lean_unbox_usize(v_sz_4117_);
lean_dec(v_sz_4117_);
v_i_boxed_4130_ = lean_unbox_usize(v_i_4118_);
lean_dec(v_i_4118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0(v_as_4116_, v_sz_boxed_4129_, v_i_boxed_4130_, v_b_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v_res_4131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4131_, 0, _res.v0);
}
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec(v___y_4125_);
lean_dec_ref(v___y_4124_);
lean_dec(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec_ref(v_as_4116_);
return v_res_4131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1(){
_start:
{
lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; 
v___x_4146_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_4147_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__0));
v___x_4148_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2));
v___x_4149_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalExt___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4146_, v___x_4147_, v___x_4148_, v___x_4149_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___boxed(lean_object* v_a_4152_){
_start:
{
lean_object* v_res_4153_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1();
v_res_4153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4153_, 0, _res.v0);
}
return v_res_4153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3(){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___x_4180_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___closed__2));
v___x_4181_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4180_, v___x_4181_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___boxed(lean_object* v_a_4184_){
_start:
{
lean_object* v_res_4185_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3();
v_res_4185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4185_, 0, _res.v0);
}
return v_res_4185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter___lam__0(lean_object* v___x_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
uint8_t v_tag_4196_; 
v_tag_4196_ = 0;
struct lean_results_1 _res = {v___x_4186_, v_tag_4196_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___lam__0___boxed(lean_object* v___x_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
lean_object* v_res_4207_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalEnter___lam__0(v___x_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_);
v_res_4207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4207_, 0, _res.v0);
}
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
lean_dec(v___y_4203_);
lean_dec_ref(v___y_4202_);
lean_dec(v___y_4201_);
lean_dec_ref(v___y_4200_);
lean_dec(v___y_4199_);
lean_dec_ref(v___y_4198_);
return v_res_4207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter___lam__1(lean_object* v_a_4208_, lean_object* v_trees_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_){
_start:
{
lean_object* v___x_4219_; 
lean_inc(v___y_4217_);
lean_inc_ref(v___y_4216_);
lean_inc(v___y_4215_);
lean_inc_ref(v___y_4214_);
lean_inc(v___y_4213_);
lean_inc_ref(v___y_4212_);
lean_inc(v___y_4211_);
lean_inc_ref(v___y_4210_);
v___x_4219_ = lean_apply_9(v_a_4208_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_, v___y_4216_, v___y_4217_, lean_box(0));
if (lean_ptr_tag(v___x_4219_) == 0)
{
lean_object* v_a_4220_; lean_object* v___x_4221_; uint8_t v_tag_4222_; 
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
lean_inc(v_a_4220_);
lean_dec_ref_known(v___x_4219_, 1);
v___x_4221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4221_, 0, v_a_4220_);
lean_ctor_set(v___x_4221_, 1, v_trees_4209_);
v_tag_4222_ = 0;
struct lean_results_1 _res = {v___x_4221_, v_tag_4222_};
return _res;
}
else
{
lean_object* v_a_4223_; uint8_t v_tag_4224_; 
lean_dec_ref(v_trees_4209_);
v_a_4223_ = lean_ctor_get(v___x_4219_, 0);
lean_inc(v_a_4223_);
lean_dec_ref_known(v___x_4219_, 1);
v_tag_4224_ = 1;
struct lean_results_1 _res = {v_a_4223_, v_tag_4224_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___lam__1___boxed(lean_object* v_a_4225_, lean_object* v_trees_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
lean_object* v_res_4236_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalEnter___lam__1(v_a_4225_, v_trees_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_);
v_res_4236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4236_, 0, _res.v0);
}
lean_dec(v___y_4234_);
lean_dec_ref(v___y_4233_);
lean_dec(v___y_4232_);
lean_dec_ref(v___y_4231_);
lean_dec(v___y_4230_);
lean_dec_ref(v___y_4229_);
lean_dec(v___y_4228_);
lean_dec_ref(v___y_4227_);
return v_res_4236_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1(lean_object* v_a_4237_, lean_object* v_trees_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_){
_start:
{
lean_object* v___x_4248_; 
lean_inc(v___y_4246_);
lean_inc_ref(v___y_4245_);
lean_inc(v___y_4244_);
lean_inc_ref(v___y_4243_);
lean_inc(v___y_4242_);
lean_inc_ref(v___y_4241_);
lean_inc(v___y_4240_);
lean_inc_ref(v___y_4239_);
v___x_4248_ = lean_apply_9(v_a_4237_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, lean_box(0));
if (lean_ptr_tag(v___x_4248_) == 0)
{
lean_object* v_a_4249_; lean_object* v___x_4250_; uint8_t v_tag_4251_; 
v_a_4249_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_a_4249_);
lean_dec_ref_known(v___x_4248_, 1);
v___x_4250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4250_, 0, v_a_4249_);
lean_ctor_set(v___x_4250_, 1, v_trees_4238_);
v_tag_4251_ = 0;
struct lean_results_1 _res = {v___x_4250_, v_tag_4251_};
return _res;
}
else
{
lean_object* v_a_4252_; uint8_t v_tag_4253_; 
lean_dec_ref(v_trees_4238_);
v_a_4252_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_a_4252_);
lean_dec_ref_known(v___x_4248_, 1);
v_tag_4253_ = 1;
struct lean_results_1 _res = {v_a_4252_, v_tag_4253_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1___boxed(lean_object* v_a_4254_, lean_object* v_trees_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_){
_start:
{
lean_object* v_res_4265_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1(v_a_4254_, v_trees_4255_, v___y_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_);
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
lean_dec(v___y_4261_);
lean_dec_ref(v___y_4260_);
lean_dec(v___y_4259_);
lean_dec_ref(v___y_4258_);
lean_dec(v___y_4257_);
lean_dec_ref(v___y_4256_);
return v_res_4265_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0(uint8_t v___x_4266_, lean_object* v___x_4267_, lean_object* v___x_4268_, lean_object* v___x_4269_, lean_object* v___x_4270_, lean_object* v___x_4271_, lean_object* v___x_4272_, lean_object* v___x_4273_, lean_object* v___x_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_){
_start:
{
if (v___x_4266_ == 0)
{
uint8_t v_tag_4284_; 
lean_dec_ref(v___y_4281_);
lean_dec(v___x_4274_);
lean_dec_ref(v___x_4273_);
lean_dec_ref(v___x_4272_);
lean_dec_ref(v___x_4271_);
lean_dec_ref(v___x_4270_);
v_tag_4284_ = 0;
struct lean_results_1 _res = {v___x_4267_, v_tag_4284_};
return _res;
}
else
{
lean_object* v_toCold_4285_; lean_object* v_currRecDepth_4286_; lean_object* v_ref_4287_; uint16_t v_optionFlags_4288_; uint8_t v_suppressElabErrors_4289_; uint8_t v_checkDeprecated_4290_; uint8_t v_isRecordingDeps_4291_; lean_object* v___x_4293_; uint8_t v_isShared_4294_; uint8_t v_isSharedCheck_4323_; 
v_toCold_4285_ = lean_ctor_get(v___y_4281_, 0);
v_currRecDepth_4286_ = lean_ctor_get(v___y_4281_, 1);
v_ref_4287_ = lean_ctor_get(v___y_4281_, 2);
v_optionFlags_4288_ = lean_ctor_get_uint16(v___y_4281_, sizeof(void*)*3);
v_suppressElabErrors_4289_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*3 + 2);
v_checkDeprecated_4290_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4291_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*3 + 4);
v_isSharedCheck_4323_ = !lean_is_exclusive(v___y_4281_);
if (v_isSharedCheck_4323_ == 0)
{
v___x_4293_ = v___y_4281_;
v_isShared_4294_ = v_isSharedCheck_4323_;
goto v_resetjp_4292_;
}
else
{
lean_inc(v_ref_4287_);
lean_inc(v_currRecDepth_4286_);
lean_inc(v_toCold_4285_);
lean_dec(v___y_4281_);
v___x_4293_ = lean_box(0);
v_isShared_4294_ = v_isSharedCheck_4323_;
goto v_resetjp_4292_;
}
v_resetjp_4292_:
{
lean_object* v_ref_4295_; lean_object* v___x_4297_; 
v_ref_4295_ = l_Lean_replaceRef(v___x_4268_, v_ref_4287_);
lean_dec(v_ref_4287_);
lean_inc(v_ref_4295_);
if (v_isShared_4294_ == 0)
{
lean_ctor_set(v___x_4293_, 2, v_ref_4295_);
v___x_4297_ = v___x_4293_;
goto v_reusejp_4296_;
}
else
{
lean_object* v_reuseFailAlloc_4322_; 
v_reuseFailAlloc_4322_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_4322_, 0, v_toCold_4285_);
lean_ctor_set(v_reuseFailAlloc_4322_, 1, v_currRecDepth_4286_);
lean_ctor_set(v_reuseFailAlloc_4322_, 2, v_ref_4295_);
lean_ctor_set_uint16(v_reuseFailAlloc_4322_, sizeof(void*)*3, v_optionFlags_4288_);
lean_ctor_set_uint8(v_reuseFailAlloc_4322_, sizeof(void*)*3 + 2, v_suppressElabErrors_4289_);
lean_ctor_set_uint8(v_reuseFailAlloc_4322_, sizeof(void*)*3 + 3, v_checkDeprecated_4290_);
lean_ctor_set_uint8(v_reuseFailAlloc_4322_, sizeof(void*)*3 + 4, v_isRecordingDeps_4291_);
v___x_4297_ = v_reuseFailAlloc_4322_;
goto v_reusejp_4296_;
}
v_reusejp_4296_:
{
lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; uint8_t v___x_4301_; 
v___x_4298_ = l_Lean_Syntax_getArg(v___x_4268_, v___x_4269_);
v___x_4299_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__2));
lean_inc_ref(v___x_4273_);
lean_inc_ref(v___x_4272_);
lean_inc_ref(v___x_4271_);
lean_inc_ref(v___x_4270_);
v___x_4300_ = l_Lean_Name_mkStr5(v___x_4270_, v___x_4271_, v___x_4272_, v___x_4273_, v___x_4299_);
lean_inc(v___x_4298_);
v___x_4301_ = l_Lean_Syntax_isOfKind(v___x_4298_, v___x_4300_);
lean_dec(v___x_4300_);
if (v___x_4301_ == 0)
{
lean_object* v___x_4302_; lean_object* v___x_4303_; uint8_t v___x_4304_; 
v___x_4302_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Conv_evalExt_spec__0___redArg___closed__0));
lean_inc_ref(v___x_4270_);
v___x_4303_ = l_Lean_Name_mkStr2(v___x_4270_, v___x_4302_);
lean_inc(v___x_4298_);
v___x_4304_ = l_Lean_Syntax_isOfKind(v___x_4298_, v___x_4303_);
lean_dec(v___x_4303_);
if (v___x_4304_ == 0)
{
uint8_t v_tag_4305_; 
lean_dec(v___x_4298_);
lean_dec_ref(v___x_4297_);
lean_dec(v_ref_4295_);
lean_dec(v___x_4274_);
lean_dec_ref(v___x_4273_);
lean_dec_ref(v___x_4272_);
lean_dec_ref(v___x_4271_);
lean_dec_ref(v___x_4270_);
v_tag_4305_ = 0;
struct lean_results_1 _res = {v___x_4267_, v_tag_4305_};
return _res;
}
else
{
lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___y_4312_; uint8_t v___y_4313_; 
v___x_4306_ = l_Lean_SourceInfo_fromRef(v_ref_4295_, v___x_4301_);
lean_dec(v_ref_4295_);
v___x_4307_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Conv_congrArgForall_spec__0_spec__0___at___00__private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_extCore_spec__0___lam__0___closed__0));
v___x_4308_ = l_Lean_Name_mkStr5(v___x_4270_, v___x_4271_, v___x_4272_, v___x_4273_, v___x_4307_);
lean_inc_n(v___x_4306_, 2);
v___x_4309_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4306_);
lean_ctor_set(v___x_4309_, 1, v___x_4307_);
v___x_4310_ = l_Lean_Syntax_node1(v___x_4306_, v___x_4274_, v___x_4298_);
v___x_4311_ = l_Lean_Syntax_node2(v___x_4306_, v___x_4308_, v___x_4309_, v___x_4310_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTactic(v___x_4311_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___x_4297_, v___y_4282_);
v___y_4312_ = _res.v0;
v___y_4313_ = _res.v1;
}
lean_dec_ref(v___x_4297_);
struct lean_results_1 _res = {v___y_4312_, v___y_4313_};
return _res;
}
}
else
{
uint8_t v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___y_4320_; uint8_t v___y_4321_; 
lean_dec(v___x_4274_);
v___x_4314_ = 0;
v___x_4315_ = l_Lean_SourceInfo_fromRef(v_ref_4295_, v___x_4314_);
lean_dec(v_ref_4295_);
v___x_4316_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_elabArg___closed__0));
v___x_4317_ = l_Lean_Name_mkStr5(v___x_4270_, v___x_4271_, v___x_4272_, v___x_4273_, v___x_4316_);
lean_inc(v___x_4315_);
v___x_4318_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4315_);
lean_ctor_set(v___x_4318_, 1, v___x_4316_);
v___x_4319_ = l_Lean_Syntax_node2(v___x_4315_, v___x_4317_, v___x_4318_, v___x_4298_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTactic(v___x_4319_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___x_4297_, v___y_4282_);
v___y_4320_ = _res.v0;
v___y_4321_ = _res.v1;
}
lean_dec_ref(v___x_4297_);
struct lean_results_1 _res = {v___y_4320_, v___y_4321_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_4324_ = _args[0];
lean_object* v___x_4325_ = _args[1];
lean_object* v___x_4326_ = _args[2];
lean_object* v___x_4327_ = _args[3];
lean_object* v___x_4328_ = _args[4];
lean_object* v___x_4329_ = _args[5];
lean_object* v___x_4330_ = _args[6];
lean_object* v___x_4331_ = _args[7];
lean_object* v___x_4332_ = _args[8];
lean_object* v___y_4333_ = _args[9];
lean_object* v___y_4334_ = _args[10];
lean_object* v___y_4335_ = _args[11];
lean_object* v___y_4336_ = _args[12];
lean_object* v___y_4337_ = _args[13];
lean_object* v___y_4338_ = _args[14];
lean_object* v___y_4339_ = _args[15];
lean_object* v___y_4340_ = _args[16];
lean_object* v___y_4341_ = _args[17];
_start:
{
uint8_t v___x_13436__boxed_4342_; lean_object* v_res_4343_; 
v___x_13436__boxed_4342_ = lean_unbox(v___x_4324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0(v___x_13436__boxed_4342_, v___x_4325_, v___x_4326_, v___x_4327_, v___x_4328_, v___x_4329_, v___x_4330_, v___x_4331_, v___x_4332_, v___y_4333_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_);
v_res_4343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4343_, 0, _res.v0);
}
lean_dec(v___y_4340_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
lean_dec(v___y_4336_);
lean_dec_ref(v___y_4335_);
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec(v___x_4327_);
lean_dec(v___x_4326_);
return v_res_4343_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; 
v___x_4344_ = lean_unsigned_to_nat(32u);
v___x_4345_ = lean_mk_empty_array_with_capacity(v___x_4344_);
v___x_4346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4346_, 0, v___x_4345_);
return v___x_4346_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4347_ = ((size_t)5ULL);
v___x_4348_ = lean_unsigned_to_nat(0u);
v___x_4349_ = lean_unsigned_to_nat(32u);
v___x_4350_ = lean_mk_empty_array_with_capacity(v___x_4349_);
v___x_4351_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__0);
v___x_4352_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4352_, 0, v___x_4351_);
lean_ctor_set(v___x_4352_, 1, v___x_4350_);
lean_ctor_set(v___x_4352_, 2, v___x_4348_);
lean_ctor_set(v___x_4352_, 3, v___x_4348_);
lean_ctor_set_usize(v___x_4352_, 4, v___x_4347_);
return v___x_4352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg(lean_object* v___y_4353_){
_start:
{
lean_object* v___x_4355_; lean_object* v_infoState_4356_; lean_object* v_trees_4357_; lean_object* v___x_4358_; lean_object* v_infoState_4359_; lean_object* v_env_4360_; lean_object* v_nextMacroScope_4361_; lean_object* v_ngen_4362_; lean_object* v_auxDeclNGen_4363_; lean_object* v_traceState_4364_; lean_object* v_cache_4365_; lean_object* v_recordedDeps_4366_; lean_object* v_messages_4367_; lean_object* v_snapshotTasks_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4389_; 
v___x_4355_ = lean_st_ref_get(v___y_4353_);
v_infoState_4356_ = lean_ctor_get(v___x_4355_, 8);
lean_inc_ref(v_infoState_4356_);
lean_dec(v___x_4355_);
v_trees_4357_ = lean_ctor_get(v_infoState_4356_, 2);
lean_inc_ref(v_trees_4357_);
lean_dec_ref(v_infoState_4356_);
v___x_4358_ = lean_st_ref_take(v___y_4353_);
v_infoState_4359_ = lean_ctor_get(v___x_4358_, 8);
v_env_4360_ = lean_ctor_get(v___x_4358_, 0);
v_nextMacroScope_4361_ = lean_ctor_get(v___x_4358_, 1);
v_ngen_4362_ = lean_ctor_get(v___x_4358_, 2);
v_auxDeclNGen_4363_ = lean_ctor_get(v___x_4358_, 3);
v_traceState_4364_ = lean_ctor_get(v___x_4358_, 4);
v_cache_4365_ = lean_ctor_get(v___x_4358_, 5);
v_recordedDeps_4366_ = lean_ctor_get(v___x_4358_, 6);
v_messages_4367_ = lean_ctor_get(v___x_4358_, 7);
v_snapshotTasks_4368_ = lean_ctor_get(v___x_4358_, 9);
v_isSharedCheck_4389_ = !lean_is_exclusive(v___x_4358_);
if (v_isSharedCheck_4389_ == 0)
{
v___x_4370_ = v___x_4358_;
v_isShared_4371_ = v_isSharedCheck_4389_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_snapshotTasks_4368_);
lean_inc(v_infoState_4359_);
lean_inc(v_messages_4367_);
lean_inc(v_recordedDeps_4366_);
lean_inc(v_cache_4365_);
lean_inc(v_traceState_4364_);
lean_inc(v_auxDeclNGen_4363_);
lean_inc(v_ngen_4362_);
lean_inc(v_nextMacroScope_4361_);
lean_inc(v_env_4360_);
lean_dec(v___x_4358_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4389_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
uint8_t v_enabled_4372_; lean_object* v_assignment_4373_; lean_object* v_lazyAssignment_4374_; lean_object* v___x_4376_; uint8_t v_isShared_4377_; uint8_t v_isSharedCheck_4387_; 
v_enabled_4372_ = lean_ctor_get_uint8(v_infoState_4359_, sizeof(void*)*3);
v_assignment_4373_ = lean_ctor_get(v_infoState_4359_, 0);
v_lazyAssignment_4374_ = lean_ctor_get(v_infoState_4359_, 1);
v_isSharedCheck_4387_ = !lean_is_exclusive(v_infoState_4359_);
if (v_isSharedCheck_4387_ == 0)
{
lean_object* v_unused_4388_; 
v_unused_4388_ = lean_ctor_get(v_infoState_4359_, 2);
lean_dec(v_unused_4388_);
v___x_4376_ = v_infoState_4359_;
v_isShared_4377_ = v_isSharedCheck_4387_;
goto v_resetjp_4375_;
}
else
{
lean_inc(v_lazyAssignment_4374_);
lean_inc(v_assignment_4373_);
lean_dec(v_infoState_4359_);
v___x_4376_ = lean_box(0);
v_isShared_4377_ = v_isSharedCheck_4387_;
goto v_resetjp_4375_;
}
v_resetjp_4375_:
{
lean_object* v___x_4378_; lean_object* v___x_4380_; 
v___x_4378_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___closed__1);
if (v_isShared_4377_ == 0)
{
lean_ctor_set(v___x_4376_, 2, v___x_4378_);
v___x_4380_ = v___x_4376_;
goto v_reusejp_4379_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v_assignment_4373_);
lean_ctor_set(v_reuseFailAlloc_4386_, 1, v_lazyAssignment_4374_);
lean_ctor_set(v_reuseFailAlloc_4386_, 2, v___x_4378_);
lean_ctor_set_uint8(v_reuseFailAlloc_4386_, sizeof(void*)*3, v_enabled_4372_);
v___x_4380_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4379_;
}
v_reusejp_4379_:
{
lean_object* v___x_4382_; 
if (v_isShared_4371_ == 0)
{
lean_ctor_set(v___x_4370_, 8, v___x_4380_);
v___x_4382_ = v___x_4370_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4385_; 
v_reuseFailAlloc_4385_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4385_, 0, v_env_4360_);
lean_ctor_set(v_reuseFailAlloc_4385_, 1, v_nextMacroScope_4361_);
lean_ctor_set(v_reuseFailAlloc_4385_, 2, v_ngen_4362_);
lean_ctor_set(v_reuseFailAlloc_4385_, 3, v_auxDeclNGen_4363_);
lean_ctor_set(v_reuseFailAlloc_4385_, 4, v_traceState_4364_);
lean_ctor_set(v_reuseFailAlloc_4385_, 5, v_cache_4365_);
lean_ctor_set(v_reuseFailAlloc_4385_, 6, v_recordedDeps_4366_);
lean_ctor_set(v_reuseFailAlloc_4385_, 7, v_messages_4367_);
lean_ctor_set(v_reuseFailAlloc_4385_, 8, v___x_4380_);
lean_ctor_set(v_reuseFailAlloc_4385_, 9, v_snapshotTasks_4368_);
v___x_4382_ = v_reuseFailAlloc_4385_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
lean_object* v___x_4383_; uint8_t v_tag_4384_; 
v___x_4383_ = lean_st_ref_put(v___y_4353_, v___x_4382_);
v_tag_4384_ = 0;
struct lean_results_1 _res = {v_trees_4357_, v_tag_4384_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg___boxed(lean_object* v___y_4390_, lean_object* v___y_4391_){
_start:
{
lean_object* v_res_4392_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg(v___y_4390_);
v_res_4392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4392_, 0, _res.v0);
}
lean_dec(v___y_4390_);
return v_res_4392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0(lean_object* v___y_4393_, lean_object* v_mkInfoTree_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v_a_4402_, lean_object* v_a_x3f_4403_){
_start:
{
lean_object* v___x_4405_; lean_object* v_infoState_4406_; lean_object* v_trees_4407_; lean_object* v___x_4408_; 
v___x_4405_ = lean_st_ref_get(v___y_4393_);
v_infoState_4406_ = lean_ctor_get(v___x_4405_, 8);
lean_inc_ref(v_infoState_4406_);
lean_dec(v___x_4405_);
v_trees_4407_ = lean_ctor_get(v_infoState_4406_, 2);
lean_inc_ref(v_trees_4407_);
lean_dec_ref(v_infoState_4406_);
lean_inc(v___y_4393_);
lean_inc_ref(v___y_4401_);
lean_inc(v___y_4400_);
lean_inc_ref(v___y_4399_);
lean_inc(v___y_4398_);
lean_inc_ref(v___y_4397_);
lean_inc(v___y_4396_);
lean_inc_ref(v___y_4395_);
v___x_4408_ = lean_apply_10(v_mkInfoTree_4394_, v_trees_4407_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4393_, lean_box(0));
if (lean_ptr_tag(v___x_4408_) == 0)
{
lean_object* v_a_4409_; lean_object* v___x_4410_; lean_object* v_infoState_4411_; lean_object* v_env_4412_; lean_object* v_nextMacroScope_4413_; lean_object* v_ngen_4414_; lean_object* v_auxDeclNGen_4415_; lean_object* v_traceState_4416_; lean_object* v_cache_4417_; lean_object* v_recordedDeps_4418_; lean_object* v_messages_4419_; lean_object* v_snapshotTasks_4420_; lean_object* v___x_4422_; uint8_t v_isShared_4423_; uint8_t v_isSharedCheck_4442_; 
v_a_4409_ = lean_ctor_get(v___x_4408_, 0);
lean_inc(v_a_4409_);
lean_dec_ref_known(v___x_4408_, 1);
v___x_4410_ = lean_st_ref_take(v___y_4393_);
v_infoState_4411_ = lean_ctor_get(v___x_4410_, 8);
v_env_4412_ = lean_ctor_get(v___x_4410_, 0);
v_nextMacroScope_4413_ = lean_ctor_get(v___x_4410_, 1);
v_ngen_4414_ = lean_ctor_get(v___x_4410_, 2);
v_auxDeclNGen_4415_ = lean_ctor_get(v___x_4410_, 3);
v_traceState_4416_ = lean_ctor_get(v___x_4410_, 4);
v_cache_4417_ = lean_ctor_get(v___x_4410_, 5);
v_recordedDeps_4418_ = lean_ctor_get(v___x_4410_, 6);
v_messages_4419_ = lean_ctor_get(v___x_4410_, 7);
v_snapshotTasks_4420_ = lean_ctor_get(v___x_4410_, 9);
v_isSharedCheck_4442_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4442_ == 0)
{
v___x_4422_ = v___x_4410_;
v_isShared_4423_ = v_isSharedCheck_4442_;
goto v_resetjp_4421_;
}
else
{
lean_inc(v_snapshotTasks_4420_);
lean_inc(v_infoState_4411_);
lean_inc(v_messages_4419_);
lean_inc(v_recordedDeps_4418_);
lean_inc(v_cache_4417_);
lean_inc(v_traceState_4416_);
lean_inc(v_auxDeclNGen_4415_);
lean_inc(v_ngen_4414_);
lean_inc(v_nextMacroScope_4413_);
lean_inc(v_env_4412_);
lean_dec(v___x_4410_);
v___x_4422_ = lean_box(0);
v_isShared_4423_ = v_isSharedCheck_4442_;
goto v_resetjp_4421_;
}
v_resetjp_4421_:
{
uint8_t v_enabled_4424_; lean_object* v_assignment_4425_; lean_object* v_lazyAssignment_4426_; lean_object* v___x_4428_; uint8_t v_isShared_4429_; uint8_t v_isSharedCheck_4440_; 
v_enabled_4424_ = lean_ctor_get_uint8(v_infoState_4411_, sizeof(void*)*3);
v_assignment_4425_ = lean_ctor_get(v_infoState_4411_, 0);
v_lazyAssignment_4426_ = lean_ctor_get(v_infoState_4411_, 1);
v_isSharedCheck_4440_ = !lean_is_exclusive(v_infoState_4411_);
if (v_isSharedCheck_4440_ == 0)
{
lean_object* v_unused_4441_; 
v_unused_4441_ = lean_ctor_get(v_infoState_4411_, 2);
lean_dec(v_unused_4441_);
v___x_4428_ = v_infoState_4411_;
v_isShared_4429_ = v_isSharedCheck_4440_;
goto v_resetjp_4427_;
}
else
{
lean_inc(v_lazyAssignment_4426_);
lean_inc(v_assignment_4425_);
lean_dec(v_infoState_4411_);
v___x_4428_ = lean_box(0);
v_isShared_4429_ = v_isSharedCheck_4440_;
goto v_resetjp_4427_;
}
v_resetjp_4427_:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4433_; 
v___x_4430_ = lean_box(0);
v___x_4431_ = l_Lean_PersistentArray_push___redArg(v_a_4402_, v_a_4409_);
if (v_isShared_4429_ == 0)
{
lean_ctor_set(v___x_4428_, 2, v___x_4431_);
v___x_4433_ = v___x_4428_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v_assignment_4425_);
lean_ctor_set(v_reuseFailAlloc_4439_, 1, v_lazyAssignment_4426_);
lean_ctor_set(v_reuseFailAlloc_4439_, 2, v___x_4431_);
lean_ctor_set_uint8(v_reuseFailAlloc_4439_, sizeof(void*)*3, v_enabled_4424_);
v___x_4433_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
lean_object* v___x_4435_; 
if (v_isShared_4423_ == 0)
{
lean_ctor_set(v___x_4422_, 8, v___x_4433_);
v___x_4435_ = v___x_4422_;
goto v_reusejp_4434_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_env_4412_);
lean_ctor_set(v_reuseFailAlloc_4438_, 1, v_nextMacroScope_4413_);
lean_ctor_set(v_reuseFailAlloc_4438_, 2, v_ngen_4414_);
lean_ctor_set(v_reuseFailAlloc_4438_, 3, v_auxDeclNGen_4415_);
lean_ctor_set(v_reuseFailAlloc_4438_, 4, v_traceState_4416_);
lean_ctor_set(v_reuseFailAlloc_4438_, 5, v_cache_4417_);
lean_ctor_set(v_reuseFailAlloc_4438_, 6, v_recordedDeps_4418_);
lean_ctor_set(v_reuseFailAlloc_4438_, 7, v_messages_4419_);
lean_ctor_set(v_reuseFailAlloc_4438_, 8, v___x_4433_);
lean_ctor_set(v_reuseFailAlloc_4438_, 9, v_snapshotTasks_4420_);
v___x_4435_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4434_;
}
v_reusejp_4434_:
{
lean_object* v___x_4436_; uint8_t v_tag_4437_; 
v___x_4436_ = lean_st_ref_put(v___y_4393_, v___x_4435_);
v_tag_4437_ = 0;
struct lean_results_1 _res = {v___x_4430_, v_tag_4437_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_4443_; uint8_t v_tag_4444_; 
lean_dec_ref(v_a_4402_);
v_a_4443_ = lean_ctor_get(v___x_4408_, 0);
lean_inc(v_a_4443_);
lean_dec_ref_known(v___x_4408_, 1);
v_tag_4444_ = 1;
struct lean_results_1 _res = {v_a_4443_, v_tag_4444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0___boxed(lean_object* v___y_4445_, lean_object* v_mkInfoTree_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_, lean_object* v_a_4454_, lean_object* v_a_x3f_4455_, lean_object* v___y_4456_){
_start:
{
lean_object* v_res_4457_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0(v___y_4445_, v_mkInfoTree_4446_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v_a_4454_, v_a_x3f_4455_);
v_res_4457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4457_, 0, _res.v0);
}
lean_dec(v_a_x3f_4455_);
lean_dec_ref(v___y_4453_);
lean_dec(v___y_4452_);
lean_dec_ref(v___y_4451_);
lean_dec(v___y_4450_);
lean_dec_ref(v___y_4449_);
lean_dec(v___y_4448_);
lean_dec_ref(v___y_4447_);
lean_dec(v___y_4445_);
return v_res_4457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(lean_object* v_x_4458_, lean_object* v_mkInfoTree_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_){
_start:
{
lean_object* v___x_4469_; lean_object* v_infoState_4470_; uint8_t v_enabled_4471_; 
v___x_4469_ = lean_st_ref_get(v___y_4467_);
v_infoState_4470_ = lean_ctor_get(v___x_4469_, 8);
lean_inc_ref(v_infoState_4470_);
lean_dec(v___x_4469_);
v_enabled_4471_ = lean_ctor_get_uint8(v_infoState_4470_, sizeof(void*)*3);
lean_dec_ref(v_infoState_4470_);
if (v_enabled_4471_ == 0)
{
lean_object* v___x_4472_; 
lean_dec_ref(v_mkInfoTree_4459_);
lean_inc(v___y_4467_);
lean_inc_ref(v___y_4466_);
lean_inc(v___y_4465_);
lean_inc_ref(v___y_4464_);
lean_inc(v___y_4463_);
lean_inc_ref(v___y_4462_);
lean_inc(v___y_4461_);
lean_inc_ref(v___y_4460_);
v___x_4472_ = lean_apply_9(v_x_4458_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4472_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4472_);
lean_dec_ref(v___x_4472_);
return _res;
}
else
{
lean_object* v___y_4473_; uint8_t v___y_4474_; lean_object* v_r_4475_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg(v___y_4467_);
v___y_4473_ = _res.v0;
v___y_4474_ = _res.v1;
}
lean_inc(v___y_4467_);
lean_inc_ref(v___y_4466_);
lean_inc(v___y_4465_);
lean_inc_ref(v___y_4464_);
lean_inc(v___y_4463_);
lean_inc_ref(v___y_4462_);
lean_inc(v___y_4461_);
lean_inc_ref(v___y_4460_);
v_r_4475_ = lean_apply_9(v_x_4458_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, lean_box(0));
if (lean_ptr_tag(v_r_4475_) == 0)
{
lean_object* v_a_4476_; lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4487_; 
v_a_4476_ = lean_ctor_get(v_r_4475_, 0);
v_isSharedCheck_4487_ = !lean_is_exclusive(v_r_4475_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4478_ = v_r_4475_;
v_isShared_4479_ = v_isSharedCheck_4487_;
goto v_resetjp_4477_;
}
else
{
lean_inc(v_a_4476_);
lean_dec(v_r_4475_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4487_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4481_; 
lean_inc(v_a_4476_);
if (v_isShared_4479_ == 0)
{
lean_ctor_set_tag(v___x_4478_, 1);
v___x_4481_ = v___x_4478_;
goto v_reusejp_4480_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_a_4476_);
v___x_4481_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4480_;
}
v_reusejp_4480_:
{
lean_object* v___y_4482_; uint8_t v___y_4483_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0(v___y_4467_, v_mkInfoTree_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4473_, v___x_4481_);
v___y_4482_ = _res.v0;
v___y_4483_ = _res.v1;
}
lean_dec_ref(v___x_4481_);
if (v___y_4483_ == 0)
{
uint8_t v_tag_4484_; 
lean_dec(v___y_4482_);
v_tag_4484_ = 0;
struct lean_results_1 _res = {v_a_4476_, v_tag_4484_};
return _res;
}
else
{
uint8_t v_tag_4485_; 
lean_dec(v_a_4476_);
v_tag_4485_ = 1;
struct lean_results_1 _res = {v___y_4482_, v_tag_4485_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4488_; lean_object* v___x_4489_; lean_object* v___y_4490_; uint8_t v___y_4491_; 
v_a_4488_ = lean_ctor_get(v_r_4475_, 0);
lean_inc(v_a_4488_);
lean_dec_ref_known(v_r_4475_, 1);
v___x_4489_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___lam__0(v___y_4467_, v_mkInfoTree_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4473_, v___x_4489_);
v___y_4490_ = _res.v0;
v___y_4491_ = _res.v1;
}
if (v___y_4491_ == 0)
{
uint8_t v_tag_4492_; 
lean_dec(v___y_4490_);
v_tag_4492_ = 1;
struct lean_results_1 _res = {v_a_4488_, v_tag_4492_};
return _res;
}
else
{
uint8_t v_tag_4493_; 
lean_dec(v_a_4488_);
v_tag_4493_ = 1;
struct lean_results_1 _res = {v___y_4490_, v_tag_4493_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg___boxed(lean_object* v_x_4494_, lean_object* v_mkInfoTree_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
lean_object* v_res_4505_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(v_x_4494_, v_mkInfoTree_4495_, v___y_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_);
v_res_4505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4505_, 0, _res.v0);
}
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec(v___y_4501_);
lean_dec_ref(v___y_4500_);
lean_dec(v___y_4499_);
lean_dec_ref(v___y_4498_);
lean_dec(v___y_4497_);
lean_dec_ref(v___y_4496_);
return v_res_4505_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg(lean_object* v_upperBound_4516_, lean_object* v_enterArgsAndSeps_4517_, lean_object* v_a_4518_, lean_object* v_b_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_){
_start:
{
uint8_t v___x_4529_; 
v___x_4529_ = lean_nat_dec_lt(v_a_4518_, v_upperBound_4516_);
if (v___x_4529_ == 0)
{
uint8_t v_tag_4530_; 
lean_dec(v_a_4518_);
v_tag_4530_ = 0;
struct lean_results_1 _res = {v_b_4519_, v_tag_4530_};
return _res;
}
else
{
lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___y_4539_; lean_object* v___x_4563_; lean_object* v___x_4564_; uint8_t v___x_4565_; 
v___x_4531_ = lean_unsigned_to_nat(2u);
v___x_4532_ = lean_box(0);
v___x_4533_ = lean_box(0);
v___x_4534_ = lean_unsigned_to_nat(0u);
v___x_4535_ = lean_unsigned_to_nat(1u);
v___x_4536_ = lean_nat_mul(v___x_4531_, v_a_4518_);
v___x_4537_ = lean_array_get_borrowed(v___x_4532_, v_enterArgsAndSeps_4517_, v___x_4536_);
v___x_4563_ = lean_nat_add(v___x_4536_, v___x_4535_);
lean_dec(v___x_4536_);
v___x_4564_ = lean_array_get_size(v_enterArgsAndSeps_4517_);
v___x_4565_ = lean_nat_dec_lt(v___x_4563_, v___x_4564_);
if (v___x_4565_ == 0)
{
lean_dec(v___x_4563_);
v___y_4539_ = v___x_4532_;
goto v___jp_4538_;
}
else
{
lean_object* v___x_4566_; 
v___x_4566_ = lean_array_fget_borrowed(v_enterArgsAndSeps_4517_, v___x_4563_);
lean_dec(v___x_4563_);
lean_inc(v___x_4566_);
v___y_4539_ = v___x_4566_;
goto v___jp_4538_;
}
v___jp_4538_:
{
lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; uint8_t v___x_4551_; lean_object* v___x_4552_; lean_object* v___f_4553_; lean_object* v___y_4554_; uint8_t v___y_4555_; 
v___x_4540_ = lean_mk_empty_array_with_capacity(v___x_4531_);
lean_inc_n(v___x_4537_, 3);
v___x_4541_ = lean_array_push(v___x_4540_, v___x_4537_);
v___x_4542_ = lean_array_push(v___x_4541_, v___y_4539_);
v___x_4543_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__1));
v___x_4544_ = lean_box(2);
v___x_4545_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4545_, 0, v___x_4544_);
lean_ctor_set(v___x_4545_, 1, v___x_4543_);
lean_ctor_set(v___x_4545_, 2, v___x_4542_);
v___x_4546_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__0));
v___x_4547_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__1));
v___x_4548_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__2));
v___x_4549_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___closed__3));
v___x_4550_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__3));
v___x_4551_ = l_Lean_Syntax_isOfKind(v___x_4537_, v___x_4550_);
v___x_4552_ = lean_box(v___x_4551_);
v___f_4553_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__0___boxed), 18, 9);
lean_closure_set(v___f_4553_, 0, v___x_4552_);
lean_closure_set(v___f_4553_, 1, v___x_4533_);
lean_closure_set(v___f_4553_, 2, v___x_4537_);
lean_closure_set(v___f_4553_, 3, v___x_4534_);
lean_closure_set(v___f_4553_, 4, v___x_4546_);
lean_closure_set(v___f_4553_, 5, v___x_4547_);
lean_closure_set(v___f_4553_, 6, v___x_4548_);
lean_closure_set(v___f_4553_, 7, v___x_4549_);
lean_closure_set(v___f_4553_, 8, v___x_4543_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___x_4545_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_);
v___y_4554_ = _res.v0;
v___y_4555_ = _res.v1;
}
if (v___y_4555_ == 0)
{
lean_object* v___f_4556_; lean_object* v___y_4557_; uint8_t v___y_4558_; 
v___f_4556_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___lam__1___boxed), 11, 1);
lean_closure_set(v___f_4556_, 0, v___y_4554_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(v___f_4553_, v___f_4556_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_);
v___y_4557_ = _res.v0;
v___y_4558_ = _res.v1;
}
if (v___y_4558_ == 0)
{
lean_object* v___x_4559_; 
lean_dec(v___y_4557_);
v___x_4559_ = lean_nat_add(v_a_4518_, v___x_4535_);
lean_dec(v_a_4518_);
v_a_4518_ = v___x_4559_;
v_b_4519_ = v___x_4533_;
goto _start;
}
else
{
lean_dec(v_a_4518_);
struct lean_results_1 _res = {v___y_4557_, v___y_4558_};
return _res;
}
}
else
{
uint8_t v_tag_4562_; 
lean_dec_ref(v___f_4553_);
lean_dec(v_a_4518_);
v_tag_4562_ = 1;
struct lean_results_1 _res = {v___y_4554_, v_tag_4562_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___boxed(lean_object* v_upperBound_4567_, lean_object* v_enterArgsAndSeps_4568_, lean_object* v_a_4569_, lean_object* v_b_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v_res_4580_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg(v_upperBound_4567_, v_enterArgsAndSeps_4568_, v_a_4569_, v_b_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_);
v_res_4580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4580_, 0, _res.v0);
}
lean_dec(v___y_4578_);
lean_dec_ref(v___y_4577_);
lean_dec(v___y_4576_);
lean_dec_ref(v___y_4575_);
lean_dec(v___y_4574_);
lean_dec_ref(v___y_4573_);
lean_dec(v___y_4572_);
lean_dec_ref(v___y_4571_);
lean_dec_ref(v_enterArgsAndSeps_4568_);
lean_dec(v_upperBound_4567_);
return v_res_4580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalEnter(lean_object* v_stx_4583_, lean_object* v_a_4584_, lean_object* v_a_4585_, lean_object* v_a_4586_, lean_object* v_a_4587_, lean_object* v_a_4588_, lean_object* v_a_4589_, lean_object* v_a_4590_, lean_object* v_a_4591_){
_start:
{
lean_object* v___x_4593_; lean_object* v_token_4594_; lean_object* v___x_4595_; lean_object* v_lbrak_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v_enterArgsAndSeps_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___f_4607_; lean_object* v___y_4608_; uint8_t v___y_4609_; 
v___x_4593_ = lean_unsigned_to_nat(0u);
v_token_4594_ = l_Lean_Syntax_getArg(v_stx_4583_, v___x_4593_);
v___x_4595_ = lean_unsigned_to_nat(1u);
v_lbrak_4596_ = l_Lean_Syntax_getArg(v_stx_4583_, v___x_4595_);
v___x_4597_ = lean_unsigned_to_nat(2u);
v___x_4598_ = l_Lean_Syntax_getArg(v_stx_4583_, v___x_4597_);
v_enterArgsAndSeps_4599_ = l_Lean_Syntax_getArgs(v___x_4598_);
lean_dec(v___x_4598_);
v___x_4600_ = lean_mk_empty_array_with_capacity(v___x_4597_);
v___x_4601_ = lean_array_push(v___x_4600_, v_token_4594_);
v___x_4602_ = lean_array_push(v___x_4601_, v_lbrak_4596_);
v___x_4603_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg___closed__1));
v___x_4604_ = lean_box(2);
v___x_4605_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4605_, 0, v___x_4604_);
lean_ctor_set(v___x_4605_, 1, v___x_4603_);
lean_ctor_set(v___x_4605_, 2, v___x_4602_);
v___x_4606_ = lean_box(0);
v___f_4607_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalEnter___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___x_4605_, v_a_4584_, v_a_4585_, v_a_4586_, v_a_4587_, v_a_4588_, v_a_4589_, v_a_4590_, v_a_4591_);
v___y_4608_ = _res.v0;
v___y_4609_ = _res.v1;
}
if (v___y_4609_ == 0)
{
lean_object* v___f_4610_; lean_object* v___y_4611_; uint8_t v___y_4612_; 
v___f_4610_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalEnter___lam__1___boxed), 11, 1);
lean_closure_set(v___f_4610_, 0, v___y_4608_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(v___f_4607_, v___f_4610_, v_a_4584_, v_a_4585_, v_a_4586_, v_a_4587_, v_a_4588_, v_a_4589_, v_a_4590_, v_a_4591_);
v___y_4611_ = _res.v0;
v___y_4612_ = _res.v1;
}
if (v___y_4612_ == 0)
{
lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___y_4616_; uint8_t v___y_4617_; 
lean_dec(v___y_4611_);
v___x_4613_ = lean_array_get_size(v_enterArgsAndSeps_4599_);
v___x_4614_ = lean_nat_add(v___x_4613_, v___x_4595_);
v___x_4615_ = lean_nat_shiftr(v___x_4614_, v___x_4595_);
lean_dec(v___x_4614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg(v___x_4615_, v_enterArgsAndSeps_4599_, v___x_4593_, v___x_4606_, v_a_4584_, v_a_4585_, v_a_4586_, v_a_4587_, v_a_4588_, v_a_4589_, v_a_4590_, v_a_4591_);
v___y_4616_ = _res.v0;
v___y_4617_ = _res.v1;
}
lean_dec_ref(v_enterArgsAndSeps_4599_);
lean_dec(v___x_4615_);
if (v___y_4617_ == 0)
{
uint8_t v_tag_4618_; 
lean_dec(v___y_4616_);
v_tag_4618_ = 0;
struct lean_results_1 _res = {v___x_4606_, v_tag_4618_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4616_, v___y_4617_};
return _res;
}
}
else
{
lean_dec_ref(v_enterArgsAndSeps_4599_);
struct lean_results_1 _res = {v___y_4611_, v___y_4612_};
return _res;
}
}
else
{
uint8_t v_tag_4619_; 
lean_dec_ref(v_enterArgsAndSeps_4599_);
v_tag_4619_ = 1;
struct lean_results_1 _res = {v___y_4608_, v_tag_4619_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalEnter___boxed(lean_object* v_stx_4620_, lean_object* v_a_4621_, lean_object* v_a_4622_, lean_object* v_a_4623_, lean_object* v_a_4624_, lean_object* v_a_4625_, lean_object* v_a_4626_, lean_object* v_a_4627_, lean_object* v_a_4628_, lean_object* v_a_4629_){
_start:
{
lean_object* v_res_4630_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalEnter(v_stx_4620_, v_a_4621_, v_a_4622_, v_a_4623_, v_a_4624_, v_a_4625_, v_a_4626_, v_a_4627_, v_a_4628_);
v_res_4630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4630_, 0, _res.v0);
}
lean_dec(v_a_4628_);
lean_dec_ref(v_a_4627_);
lean_dec(v_a_4626_);
lean_dec_ref(v_a_4625_);
lean_dec(v_a_4624_);
lean_dec_ref(v_a_4623_);
lean_dec(v_a_4622_);
lean_dec_ref(v_a_4621_);
lean_dec(v_stx_4620_);
return v_res_4630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0(lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___redArg(v___y_4638_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0___boxed(lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_){
_start:
{
lean_object* v_res_4651_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0_spec__0(v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_, v___y_4647_, v___y_4648_, v___y_4649_);
v_res_4651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4651_, 0, _res.v0);
}
lean_dec(v___y_4649_);
lean_dec_ref(v___y_4648_);
lean_dec(v___y_4647_);
lean_dec_ref(v___y_4646_);
lean_dec(v___y_4645_);
lean_dec_ref(v___y_4644_);
lean_dec(v___y_4643_);
lean_dec_ref(v___y_4642_);
return v_res_4651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0(lean_object* v_00_u03b1_4652_, lean_object* v_x_4653_, lean_object* v_mkInfoTree_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___redArg(v_x_4653_, v_mkInfoTree_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0___boxed(lean_object* v_00_u03b1_4666_, lean_object* v_x_4667_, lean_object* v_mkInfoTree_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_){
_start:
{
lean_object* v_res_4678_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__0(v_00_u03b1_4666_, v_x_4667_, v_mkInfoTree_4668_, v___y_4669_, v___y_4670_, v___y_4671_, v___y_4672_, v___y_4673_, v___y_4674_, v___y_4675_, v___y_4676_);
v_res_4678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4678_, 0, _res.v0);
}
lean_dec(v___y_4676_);
lean_dec_ref(v___y_4675_);
lean_dec(v___y_4674_);
lean_dec_ref(v___y_4673_);
lean_dec(v___y_4672_);
lean_dec_ref(v___y_4671_);
lean_dec(v___y_4670_);
lean_dec_ref(v___y_4669_);
return v_res_4678_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1(lean_object* v_upperBound_4679_, lean_object* v_enterArgsAndSeps_4680_, lean_object* v_inst_4681_, lean_object* v_R_4682_, lean_object* v_a_4683_, lean_object* v_b_4684_, lean_object* v_c_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___redArg(v_upperBound_4679_, v_enterArgsAndSeps_4680_, v_a_4683_, v_b_4684_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1___boxed(lean_object* v_upperBound_4697_, lean_object* v_enterArgsAndSeps_4698_, lean_object* v_inst_4699_, lean_object* v_R_4700_, lean_object* v_a_4701_, lean_object* v_b_4702_, lean_object* v_c_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_){
_start:
{
lean_object* v_res_4713_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Conv_evalEnter_spec__1(v_upperBound_4697_, v_enterArgsAndSeps_4698_, v_inst_4699_, v_R_4700_, v_a_4701_, v_b_4702_, v_c_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_, v___y_4709_, v___y_4710_, v___y_4711_);
v_res_4713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4713_, 0, _res.v0);
}
lean_dec(v___y_4711_);
lean_dec_ref(v___y_4710_);
lean_dec(v___y_4709_);
lean_dec_ref(v___y_4708_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec(v___y_4705_);
lean_dec_ref(v___y_4704_);
lean_dec_ref(v_enterArgsAndSeps_4698_);
lean_dec(v_upperBound_4697_);
return v_res_4713_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1(){
_start:
{
lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; 
v___x_4729_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_4730_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__1));
v___x_4731_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___closed__3));
v___x_4732_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalEnter___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4729_, v___x_4730_, v___x_4731_, v___x_4732_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___boxed(lean_object* v_a_4735_){
_start:
{
lean_object* v_res_4736_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1();
v_res_4736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4736_, 0, _res.v0);
}
return v_res_4736_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Congr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Conv_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Conv_Congr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Conv_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalSkip___regBuiltin_Lean_Elab_Tactic_Conv_evalSkip_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalCongr___regBuiltin_Lean_Elab_Tactic_Conv_evalCongr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_elabArg___regBuiltin_Lean_Elab_Tactic_Conv_elabArg__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalLhs___regBuiltin_Lean_Elab_Tactic_Conv_evalLhs_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalRhs___regBuiltin_Lean_Elab_Tactic_Conv_evalRhs_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalFun___regBuiltin_Lean_Elab_Tactic_Conv_evalFun_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalExt___regBuiltin_Lean_Elab_Tactic_Conv_evalExt_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Congr_0__Lean_Elab_Tactic_Conv_evalEnter___regBuiltin_Lean_Elab_Tactic_Conv_evalEnter__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Conv_Congr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Congr(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Conv_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Conv_Congr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Conv_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Conv_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Conv_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Conv_Congr(builtin);
}
#ifdef __cplusplus
}
#endif
