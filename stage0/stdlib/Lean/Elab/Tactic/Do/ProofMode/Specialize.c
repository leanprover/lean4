// Lean compiler output
// Module: Lean.Elab.Tactic.Do.ProofMode.Specialize
// Imports: public import Lean.Elab.Tactic.ElabTerm public import Lean.Elab.Tactic.Do.ProofMode.MGoal import Lean.Elab.Tactic.Do.ProofMode.Basic import Lean.Elab.Tactic.Do.ProofMode.Focus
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTerm(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_focusHyp(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTermWithHoles(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_pushGoals___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instInhabitedOfPure___redArg(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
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
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_instInhabitedTacticM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHyp(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__0_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__0_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__0_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__3_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "specialize"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__3_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__3_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__0_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(218, 187, 99, 122, 205, 56, 35, 106)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__3_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(124, 237, 62, 57, 45, 132, 211, 125)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__5_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__5_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__5_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__6_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__5_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__6_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__6_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__8_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__6_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__8_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__8_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__10_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__8_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__10_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__10_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__11_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__10_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__11_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__11_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__12_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__11_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(89, 242, 56, 182, 153, 42, 114, 203)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__12_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__12_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ProofMode"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__14_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__12_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 162, 5, 152, 35, 161, 128, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__14_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__14_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Specialize"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__16_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__14_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 37, 216, 217, 52, 107, 81, 131)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__16_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__16_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__17_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__16_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(134, 228, 134, 131, 92, 39, 23, 124)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__17_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__17_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__18_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__17_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(143, 84, 44, 84, 94, 37, 243, 254)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__18_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__18_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__19_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__18_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(177, 217, 191, 18, 25, 138, 163, 38)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__19_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__19_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__20_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__19_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(56, 26, 90, 163, 35, 58, 46, 128)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__20_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__20_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__21_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__20_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(168, 184, 77, 185, 84, 89, 170, 239)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__21_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__21_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__22_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__21_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 192, 102, 68, 242, 71, 106, 40)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__22_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__22_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__23_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__23_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__23_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__24_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__22_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__23_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 181, 167, 13, 84, 137, 136, 3)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__24_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__24_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__25_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__25_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__25_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__26_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__24_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__25_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(174, 86, 143, 172, 185, 64, 192, 68)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__26_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__26_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__27_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__26_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(215, 45, 16, 233, 253, 87, 107, 100)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__27_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__27_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__28_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__27_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(153, 248, 124, 248, 87, 161, 106, 245)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__28_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__28_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__29_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__28_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(48, 11, 80, 153, 37, 248, 122, 243)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__29_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__29_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__30_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__29_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 177, 224, 235, 201, 234, 118, 182)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__30_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__30_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__31_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__30_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 25, 207, 76, 204, 57, 77, 197)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__31_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__31_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__32_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__31_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 36, 163, 18, 92, 122, 68, 208)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__32_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__32_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__33_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__32_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1458348229) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(66, 4, 91, 112, 211, 207, 232, 93)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__33_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__33_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__34_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__34_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__34_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__35_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__33_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__34_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 227, 102, 41, 10, 173, 229, 224)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__35_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__35_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__36_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__36_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__36_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__37_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__35_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__36_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(173, 214, 239, 114, 51, 49, 230, 90)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__37_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__37_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__38_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__37_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(128, 248, 53, 236, 251, 118, 25, 137)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__38_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__38_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SPred"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "imp"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "imp_stateful"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 115, 245, 151, 170, 35, 10, 68)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value_aux_4),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__3_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 128, 0, 160, 79, 34, 25)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "failed to specialize "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " with "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__9_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Statefully specialize "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ". New Goal: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__14_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__5 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__6 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__3_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(241, 143, 174, 76, 41, 16, 248, 244)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "IsPure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__3_value),LEAN_SCALAR_PTR_LITERAL(237, 27, 197, 114, 200, 2, 153, 253)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "PropAsSPredTautology"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 191, 216, 96, 0, 209, 179, 40)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "imp_pure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 115, 245, 151, 170, 35, 10, 68)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value_aux_4),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__7_value),LEAN_SCALAR_PTR_LITERAL(194, 113, 147, 239, 22, 13, 55, 251)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Purely specialize "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__9_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "pure_taut"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 115, 245, 151, 170, 35, 10, 68)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value_aux_4),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__11_value),LEAN_SCALAR_PTR_LITERAL(154, 170, 199, 122, 147, 93, 65, 106)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tautological"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__13_value),LEAN_SCALAR_PTR_LITERAL(162, 116, 221, 240, 227, 37, 93, 202)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.Tactic.Do.ProofMode.Specialize"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Lean.Elab.Tactic.Do.ProofMode.mSpecializeImpPure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__16 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__16_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Precondition of specializeImpPure violated"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__17_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "forall"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 115, 245, 151, 170, 35, 10, 68)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value_aux_4),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 228, 134, 48, 205, 218, 14, 147)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Instantiate "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Lean.Elab.Tactic.Do.ProofMode.mSpecializeForall"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Precondition of specializeForall violated"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_instInhabitedTacticM___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "entails"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Could not specialize "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "focus"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Lean.Elab.Tactic.Do.ProofMode.elabMSpecialize"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Invariant of specialize violated"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unknown identifier `"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "mspecialize"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 227, 189, 220, 199, 75, 123, 209)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "elabMSpecialize"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 116, 229, 144, 100, 97, 175, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2___boxed(lean_object**);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "pure_start"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Lean.Elab.Tactic.Do.ProofMode.elabMspecializePure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Invariant of specialize_pure violated"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "mspecializePure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 62, 145, 88, 202, 28, 127)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "elabMspecializePure"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__7_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__9_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__13_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 249, 52, 165, 26, 61, 227, 217)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_95_; uint8_t v___x_96_; lean_object* v___x_97_; 
v___x_95_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_96_ = 0;
v___x_97_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__38_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_95_, v___x_96_, v___x_97_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2____boxed(lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_();
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0(lean_object* v_msgData_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v___x_108_; lean_object* v_env_109_; uint8_t v___x_110_; lean_object* v_env_111_; lean_object* v___x_112_; lean_object* v_toCold_113_; lean_object* v_mctx_114_; lean_object* v_lctx_115_; lean_object* v_options_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v_tag_119_; 
v___x_108_ = lean_st_ref_get(v___y_106_);
v_env_109_ = lean_ctor_get(v___x_108_, 0);
lean_inc_ref(v_env_109_);
lean_dec(v___x_108_);
v___x_110_ = 0;
v_env_111_ = l_Lean_Environment_setRecordingDeps(v_env_109_, v___x_110_);
v___x_112_ = lean_st_ref_get(v___y_104_);
v_toCold_113_ = lean_ctor_get(v___y_105_, 0);
v_mctx_114_ = lean_ctor_get(v___x_112_, 0);
lean_inc_ref(v_mctx_114_);
lean_dec(v___x_112_);
v_lctx_115_ = lean_ctor_get(v___y_103_, 2);
v_options_116_ = lean_ctor_get(v_toCold_113_, 2);
lean_inc_ref(v_options_116_);
lean_inc_ref(v_lctx_115_);
v___x_117_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_117_, 0, v_env_111_);
lean_ctor_set(v___x_117_, 1, v_mctx_114_);
lean_ctor_set(v___x_117_, 2, v_lctx_115_);
lean_ctor_set(v___x_117_, 3, v_options_116_);
v___x_118_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v_msgData_102_);
v_tag_119_ = 0;
struct lean_results_1 _res = {v___x_118_, v_tag_119_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0___boxed(lean_object* v_msgData_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0(v_msgData_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(lean_object* v_cls_130_, lean_object* v_msg_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_ref_137_; lean_object* v___y_138_; uint8_t v___y_139_; lean_object* v___x_140_; lean_object* v_traceState_141_; lean_object* v_env_142_; lean_object* v_nextMacroScope_143_; lean_object* v_ngen_144_; lean_object* v_auxDeclNGen_145_; lean_object* v_cache_146_; lean_object* v_recordedDeps_147_; lean_object* v_messages_148_; lean_object* v_infoState_149_; lean_object* v_snapshotTasks_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_178_; 
v_ref_137_ = lean_ctor_get(v___y_134_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0(v_msg_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v___y_138_ = _res.v0;
v___y_139_ = _res.v1;
}
v___x_140_ = lean_st_ref_take(v___y_135_);
v_traceState_141_ = lean_ctor_get(v___x_140_, 4);
v_env_142_ = lean_ctor_get(v___x_140_, 0);
v_nextMacroScope_143_ = lean_ctor_get(v___x_140_, 1);
v_ngen_144_ = lean_ctor_get(v___x_140_, 2);
v_auxDeclNGen_145_ = lean_ctor_get(v___x_140_, 3);
v_cache_146_ = lean_ctor_get(v___x_140_, 5);
v_recordedDeps_147_ = lean_ctor_get(v___x_140_, 6);
v_messages_148_ = lean_ctor_get(v___x_140_, 7);
v_infoState_149_ = lean_ctor_get(v___x_140_, 8);
v_snapshotTasks_150_ = lean_ctor_get(v___x_140_, 9);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_178_ == 0)
{
v___x_152_ = v___x_140_;
v_isShared_153_ = v_isSharedCheck_178_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_snapshotTasks_150_);
lean_inc(v_infoState_149_);
lean_inc(v_messages_148_);
lean_inc(v_recordedDeps_147_);
lean_inc(v_cache_146_);
lean_inc(v_traceState_141_);
lean_inc(v_auxDeclNGen_145_);
lean_inc(v_ngen_144_);
lean_inc(v_nextMacroScope_143_);
lean_inc(v_env_142_);
lean_dec(v___x_140_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_178_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
uint64_t v_tid_154_; lean_object* v_traces_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_177_; 
v_tid_154_ = lean_ctor_get_uint64(v_traceState_141_, sizeof(void*)*1);
v_traces_155_ = lean_ctor_get(v_traceState_141_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v_traceState_141_);
if (v_isSharedCheck_177_ == 0)
{
v___x_157_ = v_traceState_141_;
v_isShared_158_ = v_isSharedCheck_177_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_traces_155_);
lean_dec(v_traceState_141_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_177_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v___x_160_; double v___x_161_; uint8_t v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_159_ = lean_box(0);
v___x_160_ = lean_box(0);
v___x_161_ = lean_float_of_bits(0ULL);
v___x_162_ = 0;
v___x_163_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__0));
v___x_164_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_164_, 0, v_cls_130_);
lean_ctor_set(v___x_164_, 1, v___x_160_);
lean_ctor_set(v___x_164_, 2, v___x_163_);
lean_ctor_set_float(v___x_164_, sizeof(void*)*3, v___x_161_);
lean_ctor_set_float(v___x_164_, sizeof(void*)*3 + 8, v___x_161_);
lean_ctor_set_uint8(v___x_164_, sizeof(void*)*3 + 16, v___x_162_);
v___x_165_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___closed__1));
v___x_166_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_166_, 0, v___x_164_);
lean_ctor_set(v___x_166_, 1, v___y_138_);
lean_ctor_set(v___x_166_, 2, v___x_165_);
lean_inc(v_ref_137_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v_ref_137_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = l_Lean_PersistentArray_push___redArg(v_traces_155_, v___x_167_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_168_);
v___x_170_ = v___x_157_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_168_);
lean_ctor_set_uint64(v_reuseFailAlloc_176_, sizeof(void*)*1, v_tid_154_);
v___x_170_ = v_reuseFailAlloc_176_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_172_; 
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 4, v___x_170_);
v___x_172_ = v___x_152_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_env_142_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_nextMacroScope_143_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_ngen_144_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_auxDeclNGen_145_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v___x_170_);
lean_ctor_set(v_reuseFailAlloc_175_, 5, v_cache_146_);
lean_ctor_set(v_reuseFailAlloc_175_, 6, v_recordedDeps_147_);
lean_ctor_set(v_reuseFailAlloc_175_, 7, v_messages_148_);
lean_ctor_set(v_reuseFailAlloc_175_, 8, v_infoState_149_);
lean_ctor_set(v_reuseFailAlloc_175_, 9, v_snapshotTasks_150_);
v___x_172_ = v_reuseFailAlloc_175_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
v___x_173_ = lean_st_ref_put(v___y_135_, v___x_172_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_174_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg___boxed(lean_object* v_cls_179_, lean_object* v_msg_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(v_cls_179_, v_msg_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(lean_object* v_msg_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v_ref_193_; lean_object* v___y_194_; uint8_t v___y_195_; lean_object* v___x_196_; uint8_t v_tag_197_; 
v_ref_193_ = lean_ctor_get(v___y_190_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0_spec__0(v_msg_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v___y_194_ = _res.v0;
v___y_195_ = _res.v1;
}
lean_inc(v_ref_193_);
v___x_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_196_, 0, v_ref_193_);
lean_ctor_set(v___x_196_, 1, v___y_194_);
v_tag_197_ = 1;
struct lean_results_1 _res = {v___x_196_, v_tag_197_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg___boxed(lean_object* v_msg_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v_msg_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
return v_res_204_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__5));
v___x_218_ = l_Lean_stringToMessageData(v___x_217_);
return v___x_218_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__7));
v___x_221_ = l_Lean_stringToMessageData(v___x_220_);
return v___x_221_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11(void){
_start:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_225_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_226_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__10));
v___x_227_ = l_Lean_Name_append(v___x_226_, v___x_225_);
return v___x_227_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__12));
v___x_230_ = l_Lean_stringToMessageData(v___x_229_);
return v___x_230_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__14));
v___x_233_ = l_Lean_stringToMessageData(v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful(lean_object* v_P_234_, lean_object* v_QR_235_, lean_object* v_arg_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
uint8_t v___x_249_; 
v___x_249_ = l_Lean_Syntax_isIdent(v_arg_236_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
v___x_250_ = lean_box(0);
v_tag_251_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_251_};
return _res;
}
else
{
lean_object* v___x_252_; 
lean_inc_ref(v_QR_235_);
v___x_252_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_QR_235_);
if (lean_obj_tag(v___x_252_) == 1)
{
lean_object* v_val_253_; lean_object* v_p_254_; 
v_val_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_val_253_);
lean_dec_ref_known(v___x_252_, 1);
v_p_254_ = lean_ctor_get(v_val_253_, 2);
lean_inc_ref(v_p_254_);
if (lean_ptr_tag(v_p_254_) == 5)
{
lean_object* v_fn_255_; 
v_fn_255_ = lean_ctor_get(v_p_254_, 0);
if (lean_ptr_tag(v_fn_255_) == 5)
{
lean_object* v_fn_256_; 
v_fn_256_ = lean_ctor_get(v_fn_255_, 0);
if (lean_ptr_tag(v_fn_256_) == 5)
{
lean_object* v_fn_257_; 
v_fn_257_ = lean_ctor_get(v_fn_256_, 0);
if (lean_ptr_tag(v_fn_257_) == 4)
{
lean_object* v_declName_258_; 
v_declName_258_ = lean_ctor_get(v_fn_257_, 0);
if (lean_obj_tag(v_declName_258_) == 1)
{
lean_object* v_pre_259_; 
v_pre_259_ = lean_ctor_get(v_declName_258_, 0);
if (lean_obj_tag(v_pre_259_) == 1)
{
lean_object* v_pre_260_; 
v_pre_260_ = lean_ctor_get(v_pre_259_, 0);
if (lean_obj_tag(v_pre_260_) == 1)
{
lean_object* v_pre_261_; 
v_pre_261_ = lean_ctor_get(v_pre_260_, 0);
if (lean_obj_tag(v_pre_261_) == 1)
{
lean_object* v_pre_262_; 
v_pre_262_ = lean_ctor_get(v_pre_261_, 0);
if (lean_obj_tag(v_pre_262_) == 0)
{
lean_object* v_name_263_; lean_object* v_uniq_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_365_; 
v_name_263_ = lean_ctor_get(v_val_253_, 0);
v_uniq_264_ = lean_ctor_get(v_val_253_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_val_253_);
if (v_isSharedCheck_365_ == 0)
{
lean_object* v_unused_366_; 
v_unused_366_ = lean_ctor_get(v_val_253_, 2);
lean_dec(v_unused_366_);
v___x_266_ = v_val_253_;
v_isShared_267_ = v_isSharedCheck_365_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_uniq_264_);
lean_inc(v_name_263_);
lean_dec(v_val_253_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_365_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v_arg_268_; lean_object* v_arg_269_; lean_object* v_arg_270_; lean_object* v_us_271_; lean_object* v_str_272_; lean_object* v_str_273_; lean_object* v_str_274_; lean_object* v_str_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_arg_268_ = lean_ctor_get(v_p_254_, 1);
v_arg_269_ = lean_ctor_get(v_fn_255_, 1);
v_arg_270_ = lean_ctor_get(v_fn_256_, 1);
v_us_271_ = lean_ctor_get(v_fn_257_, 1);
v_str_272_ = lean_ctor_get(v_declName_258_, 1);
v_str_273_ = lean_ctor_get(v_pre_259_, 1);
v_str_274_ = lean_ctor_get(v_pre_260_, 1);
v_str_275_ = lean_ctor_get(v_pre_261_, 1);
v___x_276_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_277_ = lean_string_dec_eq(v_str_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
else
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_279_ = lean_string_dec_eq(v_str_274_, v___x_278_);
if (v___x_279_ == 0)
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
else
{
lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_280_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v___x_281_ = lean_string_dec_eq(v_str_273_, v___x_280_);
if (v___x_281_ == 0)
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
else
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__2));
v___x_283_ = lean_string_dec_eq(v_str_272_, v___x_282_);
if (v___x_283_ == 0)
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
else
{
if (lean_obj_tag(v_us_271_) == 1)
{
lean_object* v_tail_284_; 
v_tail_284_ = lean_ctor_get(v_us_271_, 1);
if (lean_obj_tag(v_tail_284_) == 0)
{
lean_object* v_head_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_head_285_ = lean_ctor_get(v_us_271_, 0);
lean_inc_ref(v_P_234_);
lean_inc_ref_n(v_arg_270_, 2);
lean_inc_n(v_head_285_, 2);
v___x_286_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_head_285_, v_arg_270_, v_P_234_, v_QR_235_);
v___x_287_ = l_Lean_Syntax_getId(v_arg_236_);
v___x_288_ = l_Lean_Elab_Tactic_Do_ProofMode_focusHyp(v_head_285_, v_arg_270_, v___x_286_, v___x_287_);
lean_dec(v___x_287_);
if (lean_obj_tag(v___x_288_) == 1)
{
lean_object* v_val_289_; lean_object* v_focusHyp_290_; lean_object* v_restHyps_291_; lean_object* v_proof_292_; lean_object* v___x_293_; 
v_val_289_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_val_289_);
lean_dec_ref_known(v___x_288_, 1);
v_focusHyp_290_ = lean_ctor_get(v_val_289_, 0);
lean_inc_ref_n(v_focusHyp_290_, 2);
v_restHyps_291_ = lean_ctor_get(v_val_289_, 1);
lean_inc_ref(v_restHyps_291_);
v_proof_292_ = lean_ctor_get(v_val_289_, 2);
lean_inc_ref(v_proof_292_);
lean_dec(v_val_289_);
v___x_293_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_focusHyp_290_);
if (lean_obj_tag(v___x_293_) == 1)
{
lean_object* v_val_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_360_; 
v_val_294_ = lean_ctor_get(v___x_293_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_293_);
if (v_isSharedCheck_360_ == 0)
{
v___x_296_ = v___x_293_;
v_isShared_297_ = v_isSharedCheck_360_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_val_294_);
lean_dec(v___x_293_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_360_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
uint8_t v___x_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v___x_298_ = 0;
lean_inc_ref(v_arg_270_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v_arg_236_, v_arg_270_, v_val_294_, v___x_298_, v_a_241_, v_a_242_, v_a_243_, v_a_244_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v_toCold_301_; lean_object* v_options_302_; lean_object* v_inheritedTraceOptions_303_; uint8_t v_hasTrace_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___y_319_; lean_object* v___y_320_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; 
lean_dec(v___y_299_);
v_toCold_301_ = lean_ctor_get(v_a_243_, 0);
v_options_302_ = lean_ctor_get(v_toCold_301_, 2);
v_inheritedTraceOptions_303_ = lean_ctor_get(v_toCold_301_, 11);
v_hasTrace_304_ = lean_ctor_get_uint8(v_options_302_, sizeof(void*)*1);
v___x_305_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__4));
lean_inc_ref(v_us_271_);
v___x_306_ = l_Lean_mkConst(v___x_305_, v_us_271_);
lean_inc_ref(v_arg_268_);
lean_inc_ref(v_focusHyp_290_);
lean_inc_ref(v_P_234_);
lean_inc_ref(v_arg_270_);
v___x_307_ = l_Lean_mkApp6(v___x_306_, v_arg_270_, v_P_234_, v_restHyps_291_, v_focusHyp_290_, v_arg_268_, v_proof_292_);
if (v_hasTrace_304_ == 0)
{
lean_dec_ref(v_P_234_);
v___y_319_ = v_a_237_;
v___y_320_ = v_a_238_;
v___y_321_ = v_a_239_;
v___y_322_ = v_a_240_;
v___y_323_ = v_a_241_;
v___y_324_ = v_a_242_;
v___y_325_ = v_a_243_;
v___y_326_ = v_a_244_;
goto v___jp_318_;
}
else
{
lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_341_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_342_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11);
v___x_343_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_303_, v_options_302_, v___x_342_);
if (v___x_343_ == 0)
{
lean_dec_ref(v_P_234_);
v___y_319_ = v_a_237_;
v___y_320_ = v_a_238_;
v___y_321_ = v_a_239_;
v___y_322_ = v_a_240_;
v___y_323_ = v_a_241_;
v___y_324_ = v_a_242_;
v___y_325_ = v_a_243_;
v___y_326_ = v_a_244_;
goto v___jp_318_;
}
else
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___y_356_; uint8_t v___y_357_; 
v___x_344_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__13);
lean_inc_ref(v_p_254_);
v___x_345_ = l_Lean_MessageData_ofExpr(v_p_254_);
v___x_346_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_344_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
v___x_347_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_346_);
lean_ctor_set(v___x_348_, 1, v___x_347_);
lean_inc_ref(v_focusHyp_290_);
v___x_349_ = l_Lean_MessageData_ofExpr(v_focusHyp_290_);
v___x_350_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_348_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
v___x_351_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15);
v___x_352_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_350_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
lean_inc_ref(v_arg_268_);
lean_inc_ref(v_arg_270_);
lean_inc(v_head_285_);
v___x_353_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_head_285_, v_arg_270_, v_P_234_, v_arg_268_);
v___x_354_ = l_Lean_MessageData_ofExpr(v___x_353_);
v___x_355_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_352_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(v___x_341_, v___x_355_, v_a_241_, v_a_242_, v_a_243_, v_a_244_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_dec(v___y_356_);
v___y_319_ = v_a_237_;
v___y_320_ = v_a_238_;
v___y_321_ = v_a_239_;
v___y_322_ = v_a_240_;
v___y_323_ = v_a_241_;
v___y_324_ = v_a_242_;
v___y_325_ = v_a_243_;
v___y_326_ = v_a_244_;
goto v___jp_318_;
}
else
{
uint8_t v_tag_358_; 
lean_dec_ref(v___x_307_);
lean_del_object(v___x_296_);
lean_dec_ref(v_focusHyp_290_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
v_tag_358_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_358_};
return _res;
}
}
}
v___jp_308_:
{
lean_object* v___x_310_; 
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 2, v_arg_268_);
v___x_310_ = v___x_266_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_name_263_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_uniq_264_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_arg_268_);
v___x_310_ = v_reuseFailAlloc_317_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_314_; 
v___x_311_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_310_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v___x_307_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v___x_312_);
v___x_314_ = v___x_296_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_312_);
v___x_314_ = v_reuseFailAlloc_316_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
uint8_t v_tag_315_; 
v_tag_315_ = 0;
struct lean_results_1 _res = {v___x_314_, v_tag_315_};
return _res;
}
}
}
v___jp_318_:
{
lean_object* v___y_327_; uint8_t v___y_328_; 
lean_inc_ref(v_arg_269_);
lean_inc_ref(v_focusHyp_290_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_focusHyp_290_, v_arg_269_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
uint8_t v___x_329_; 
v___x_329_ = lean_unbox(v___y_327_);
lean_dec(v___y_327_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___y_337_; uint8_t v___y_338_; uint8_t v_tag_339_; 
lean_dec_ref(v___x_307_);
lean_del_object(v___x_296_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
v___x_330_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__6);
v___x_331_ = l_Lean_MessageData_ofExpr(v_p_254_);
v___x_332_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_330_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
v___x_333_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_334_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
v___x_335_ = l_Lean_MessageData_ofExpr(v_focusHyp_290_);
v___x_336_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_334_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v___x_336_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_337_ = _res.v0;
v___y_338_ = _res.v1;
}
v_tag_339_ = 1;
struct lean_results_1 _res = {v___y_337_, v_tag_339_};
return _res;
}
else
{
lean_inc_ref(v_arg_268_);
lean_dec_ref(v_focusHyp_290_);
lean_dec_ref_known(v_p_254_, 2);
goto v___jp_308_;
}
}
else
{
uint8_t v_tag_340_; 
lean_dec_ref(v___x_307_);
lean_del_object(v___x_296_);
lean_dec_ref(v_focusHyp_290_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
v_tag_340_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_340_};
return _res;
}
}
}
else
{
uint8_t v_tag_359_; 
lean_del_object(v___x_296_);
lean_dec_ref(v_proof_292_);
lean_dec_ref(v_restHyps_291_);
lean_dec_ref(v_focusHyp_290_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec_ref(v_P_234_);
v_tag_359_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_359_};
return _res;
}
}
}
else
{
lean_object* v___x_361_; uint8_t v_tag_362_; 
lean_dec(v___x_293_);
lean_dec_ref(v_proof_292_);
lean_dec_ref(v_restHyps_291_);
lean_dec_ref(v_focusHyp_290_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_P_234_);
v___x_361_ = lean_box(0);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
else
{
lean_object* v___x_363_; uint8_t v_tag_364_; 
lean_dec(v___x_288_);
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_P_234_);
v___x_363_ = lean_box(0);
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
}
else
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_del_object(v___x_266_);
lean_dec(v_uniq_264_);
lean_dec(v_name_263_);
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref_known(v_p_254_, 2);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_dec_ref(v_p_254_);
lean_dec(v_val_253_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
goto v___jp_246_;
}
}
else
{
lean_object* v___x_367_; uint8_t v_tag_368_; 
lean_dec(v___x_252_);
lean_dec(v_arg_236_);
lean_dec_ref(v_QR_235_);
lean_dec_ref(v_P_234_);
v___x_367_ = lean_box(0);
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
}
v___jp_246_:
{
lean_object* v___x_247_; uint8_t v_tag_248_; 
v___x_247_ = lean_box(0);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___boxed(lean_object* v_P_369_, lean_object* v_QR_370_, lean_object* v_arg_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful(v_P_369_, v_QR_370_, v_arg_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec_ref(v_a_372_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0(lean_object* v_00_u03b1_382_, lean_object* v_msg_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v_msg_383_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___boxed(lean_object* v_00_u03b1_395_, lean_object* v_msg_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0(v_00_u03b1_395_, v_msg_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1(lean_object* v_cls_407_, lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(v_cls_407_, v_msg_408_, v___y_413_, v___y_414_, v___y_415_, v___y_416_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___boxed(lean_object* v_cls_420_, lean_object* v_msg_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1(v_cls_420_, v_msg_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
return v_res_431_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0(void){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l_instMonadEIO___redArg();
return v___x_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0(lean_object* v_msg_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v_toApplicative_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_543_; 
v___x_449_ = lean_obj_once(&l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0, &l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0_once, _init_l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__0);
v___x_450_ = l_StateRefT_x27_instMonad___redArg(v___x_449_);
v_toApplicative_451_ = lean_ctor_get(v___x_450_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v___x_450_, 1);
lean_dec(v_unused_544_);
v___x_453_ = v___x_450_;
v_isShared_454_ = v_isSharedCheck_543_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_toApplicative_451_);
lean_dec(v___x_450_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_543_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v_toFunctor_455_; lean_object* v_toSeq_456_; lean_object* v_toSeqLeft_457_; lean_object* v_toSeqRight_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_541_; 
v_toFunctor_455_ = lean_ctor_get(v_toApplicative_451_, 0);
v_toSeq_456_ = lean_ctor_get(v_toApplicative_451_, 2);
v_toSeqLeft_457_ = lean_ctor_get(v_toApplicative_451_, 3);
v_toSeqRight_458_ = lean_ctor_get(v_toApplicative_451_, 4);
v_isSharedCheck_541_ = !lean_is_exclusive(v_toApplicative_451_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; 
v_unused_542_ = lean_ctor_get(v_toApplicative_451_, 1);
lean_dec(v_unused_542_);
v___x_460_ = v_toApplicative_451_;
v_isShared_461_ = v_isSharedCheck_541_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_toSeqRight_458_);
lean_inc(v_toSeqLeft_457_);
lean_inc(v_toSeq_456_);
lean_inc(v_toFunctor_455_);
lean_dec(v_toApplicative_451_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_541_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___f_462_; lean_object* v___f_463_; lean_object* v___f_464_; lean_object* v___f_465_; lean_object* v___x_466_; lean_object* v___f_467_; lean_object* v___f_468_; lean_object* v___f_469_; lean_object* v___x_471_; 
v___f_462_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__1));
v___f_463_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__2));
lean_inc_ref(v_toFunctor_455_);
v___f_464_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_464_, 0, v_toFunctor_455_);
v___f_465_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_465_, 0, v_toFunctor_455_);
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v___f_464_);
lean_ctor_set(v___x_466_, 1, v___f_465_);
v___f_467_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_467_, 0, v_toSeqRight_458_);
v___f_468_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_468_, 0, v_toSeqLeft_457_);
v___f_469_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_469_, 0, v_toSeq_456_);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 4, v___f_467_);
lean_ctor_set(v___x_460_, 3, v___f_468_);
lean_ctor_set(v___x_460_, 2, v___f_469_);
lean_ctor_set(v___x_460_, 1, v___f_462_);
lean_ctor_set(v___x_460_, 0, v___x_466_);
v___x_471_ = v___x_460_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v___f_462_);
lean_ctor_set(v_reuseFailAlloc_540_, 2, v___f_469_);
lean_ctor_set(v_reuseFailAlloc_540_, 3, v___f_468_);
lean_ctor_set(v_reuseFailAlloc_540_, 4, v___f_467_);
v___x_471_ = v_reuseFailAlloc_540_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
lean_object* v___x_473_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___f_463_);
lean_ctor_set(v___x_453_, 0, v___x_471_);
v___x_473_ = v___x_453_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_471_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v___f_463_);
v___x_473_ = v_reuseFailAlloc_539_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_474_; lean_object* v_toApplicative_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_537_; 
v___x_474_ = l_StateRefT_x27_instMonad___redArg(v___x_473_);
v_toApplicative_475_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; 
v_unused_538_ = lean_ctor_get(v___x_474_, 1);
lean_dec(v_unused_538_);
v___x_477_ = v___x_474_;
v_isShared_478_ = v_isSharedCheck_537_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_toApplicative_475_);
lean_dec(v___x_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_537_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_toFunctor_479_; lean_object* v_toSeq_480_; lean_object* v_toSeqLeft_481_; lean_object* v_toSeqRight_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_535_; 
v_toFunctor_479_ = lean_ctor_get(v_toApplicative_475_, 0);
v_toSeq_480_ = lean_ctor_get(v_toApplicative_475_, 2);
v_toSeqLeft_481_ = lean_ctor_get(v_toApplicative_475_, 3);
v_toSeqRight_482_ = lean_ctor_get(v_toApplicative_475_, 4);
v_isSharedCheck_535_ = !lean_is_exclusive(v_toApplicative_475_);
if (v_isSharedCheck_535_ == 0)
{
lean_object* v_unused_536_; 
v_unused_536_ = lean_ctor_get(v_toApplicative_475_, 1);
lean_dec(v_unused_536_);
v___x_484_ = v_toApplicative_475_;
v_isShared_485_ = v_isSharedCheck_535_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_toSeqRight_482_);
lean_inc(v_toSeqLeft_481_);
lean_inc(v_toSeq_480_);
lean_inc(v_toFunctor_479_);
lean_dec(v_toApplicative_475_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_535_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___f_486_; lean_object* v___f_487_; lean_object* v___f_488_; lean_object* v___f_489_; lean_object* v___x_490_; lean_object* v___f_491_; lean_object* v___f_492_; lean_object* v___f_493_; lean_object* v___x_495_; 
v___f_486_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__3));
v___f_487_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__4));
lean_inc_ref(v_toFunctor_479_);
v___f_488_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_488_, 0, v_toFunctor_479_);
v___f_489_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_489_, 0, v_toFunctor_479_);
v___x_490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_490_, 0, v___f_488_);
lean_ctor_set(v___x_490_, 1, v___f_489_);
v___f_491_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_491_, 0, v_toSeqRight_482_);
v___f_492_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_492_, 0, v_toSeqLeft_481_);
v___f_493_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_493_, 0, v_toSeq_480_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v___f_491_);
lean_ctor_set(v___x_484_, 3, v___f_492_);
lean_ctor_set(v___x_484_, 2, v___f_493_);
lean_ctor_set(v___x_484_, 1, v___f_486_);
lean_ctor_set(v___x_484_, 0, v___x_490_);
v___x_495_ = v___x_484_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v___f_486_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v___f_493_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v___f_492_);
lean_ctor_set(v_reuseFailAlloc_534_, 4, v___f_491_);
v___x_495_ = v_reuseFailAlloc_534_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
lean_object* v___x_497_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v___f_487_);
lean_ctor_set(v___x_477_, 0, v___x_495_);
v___x_497_ = v___x_477_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v___f_487_);
v___x_497_ = v_reuseFailAlloc_533_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_498_; lean_object* v_toApplicative_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_531_; 
v___x_498_ = l_StateRefT_x27_instMonad___redArg(v___x_497_);
v_toApplicative_499_ = lean_ctor_get(v___x_498_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_531_ == 0)
{
lean_object* v_unused_532_; 
v_unused_532_ = lean_ctor_get(v___x_498_, 1);
lean_dec(v_unused_532_);
v___x_501_ = v___x_498_;
v_isShared_502_ = v_isSharedCheck_531_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_toApplicative_499_);
lean_dec(v___x_498_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_531_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_toFunctor_503_; lean_object* v_toSeq_504_; lean_object* v_toSeqLeft_505_; lean_object* v_toSeqRight_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_529_; 
v_toFunctor_503_ = lean_ctor_get(v_toApplicative_499_, 0);
v_toSeq_504_ = lean_ctor_get(v_toApplicative_499_, 2);
v_toSeqLeft_505_ = lean_ctor_get(v_toApplicative_499_, 3);
v_toSeqRight_506_ = lean_ctor_get(v_toApplicative_499_, 4);
v_isSharedCheck_529_ = !lean_is_exclusive(v_toApplicative_499_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; 
v_unused_530_ = lean_ctor_get(v_toApplicative_499_, 1);
lean_dec(v_unused_530_);
v___x_508_ = v_toApplicative_499_;
v_isShared_509_ = v_isSharedCheck_529_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_toSeqRight_506_);
lean_inc(v_toSeqLeft_505_);
lean_inc(v_toSeq_504_);
lean_inc(v_toFunctor_503_);
lean_dec(v_toApplicative_499_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_529_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___f_510_; lean_object* v___f_511_; lean_object* v___f_512_; lean_object* v___f_513_; lean_object* v___x_514_; lean_object* v___f_515_; lean_object* v___f_516_; lean_object* v___f_517_; lean_object* v___x_519_; 
v___f_510_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__5));
v___f_511_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___closed__6));
lean_inc_ref(v_toFunctor_503_);
v___f_512_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_512_, 0, v_toFunctor_503_);
v___f_513_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_513_, 0, v_toFunctor_503_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v___f_512_);
lean_ctor_set(v___x_514_, 1, v___f_513_);
v___f_515_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_515_, 0, v_toSeqRight_506_);
v___f_516_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_516_, 0, v_toSeqLeft_505_);
v___f_517_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_517_, 0, v_toSeq_504_);
if (v_isShared_509_ == 0)
{
lean_ctor_set(v___x_508_, 4, v___f_515_);
lean_ctor_set(v___x_508_, 3, v___f_516_);
lean_ctor_set(v___x_508_, 2, v___f_517_);
lean_ctor_set(v___x_508_, 1, v___f_510_);
lean_ctor_set(v___x_508_, 0, v___x_514_);
v___x_519_ = v___x_508_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v___f_510_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v___f_517_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v___f_516_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v___f_515_);
v___x_519_ = v_reuseFailAlloc_528_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_521_; 
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 1, v___f_511_);
lean_ctor_set(v___x_501_, 0, v___x_519_);
v___x_521_ = v___x_501_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_519_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___f_511_);
v___x_521_ = v_reuseFailAlloc_527_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_9522__overap_525_; lean_object* v___x_526_; 
v___x_522_ = l_StateRefT_x27_instMonad___redArg(v___x_521_);
v___x_523_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_523_, 0, lean_box(0));
lean_closure_set(v___x_523_, 1, lean_box(0));
lean_closure_set(v___x_523_, 2, v___x_522_);
v___x_524_ = l_OptionT_instInhabitedOfPure___redArg(v___x_523_);
v___x_9522__overap_525_ = lean_panic_fn_borrowed(v___x_524_, v_msg_439_);
lean_dec(v___x_524_);
lean_inc(v___y_447_);
lean_inc_ref(v___y_446_);
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
lean_inc(v___y_443_);
lean_inc_ref(v___y_442_);
lean_inc(v___y_441_);
lean_inc_ref(v___y_440_);
v___x_526_ = lean_apply_9(v___x_9522__overap_525_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_526_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_526_);
lean_dec_ref(v___x_526_);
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
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0___boxed(lean_object* v_msg_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0(v_msg_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
return v_res_555_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = lean_box(0);
v___x_557_ = l_Lean_mkSort(v___x_556_);
return v___x_557_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__0);
v___x_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_559_, 0, v___x_558_);
return v___x_559_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__9));
v___x_586_ = l_Lean_stringToMessageData(v___x_585_);
return v___x_586_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18(void){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_605_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__17));
v___x_606_ = lean_unsigned_to_nat(37u);
v___x_607_ = lean_unsigned_to_nat(45u);
v___x_608_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__16));
v___x_609_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15));
v___x_610_ = l_mkPanicMessageWithDecl(v___x_609_, v___x_608_, v___x_607_, v___x_606_, v___x_605_);
return v___x_610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure(lean_object* v_P_611_, lean_object* v_QR_612_, lean_object* v_arg_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_QR_612_);
if (lean_obj_tag(v___x_626_) == 1)
{
lean_object* v_val_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_756_; 
v_val_627_ = lean_ctor_get(v___x_626_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_626_);
if (v_isSharedCheck_756_ == 0)
{
v___x_629_ = v___x_626_;
v_isShared_630_ = v_isSharedCheck_756_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_val_627_);
lean_dec(v___x_626_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_756_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v_p_631_; 
v_p_631_ = lean_ctor_get(v_val_627_, 2);
lean_inc_ref(v_p_631_);
if (lean_ptr_tag(v_p_631_) == 5)
{
lean_object* v_name_632_; lean_object* v_uniq_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_754_; 
v_name_632_ = lean_ctor_get(v_val_627_, 0);
v_uniq_633_ = lean_ctor_get(v_val_627_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_val_627_);
if (v_isSharedCheck_754_ == 0)
{
lean_object* v_unused_755_; 
v_unused_755_ = lean_ctor_get(v_val_627_, 2);
lean_dec(v_unused_755_);
v___x_635_ = v_val_627_;
v_isShared_636_ = v_isSharedCheck_754_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_uniq_633_);
lean_inc(v_name_632_);
lean_dec(v_val_627_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_754_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v_fn_637_; lean_object* v_arg_638_; lean_object* v___y_640_; 
v_fn_637_ = lean_ctor_get(v_p_631_, 0);
v_arg_638_ = lean_ctor_get(v_p_631_, 1);
lean_inc_ref(v_arg_638_);
if (lean_ptr_tag(v_fn_637_) == 5)
{
lean_object* v_fn_650_; 
v_fn_650_ = lean_ctor_get(v_fn_637_, 0);
if (lean_ptr_tag(v_fn_650_) == 5)
{
lean_object* v_fn_651_; 
v_fn_651_ = lean_ctor_get(v_fn_650_, 0);
if (lean_ptr_tag(v_fn_651_) == 4)
{
lean_object* v_declName_652_; 
v_declName_652_ = lean_ctor_get(v_fn_651_, 0);
if (lean_obj_tag(v_declName_652_) == 1)
{
lean_object* v_pre_653_; 
v_pre_653_ = lean_ctor_get(v_declName_652_, 0);
if (lean_obj_tag(v_pre_653_) == 1)
{
lean_object* v_pre_654_; 
v_pre_654_ = lean_ctor_get(v_pre_653_, 0);
if (lean_obj_tag(v_pre_654_) == 1)
{
lean_object* v_pre_655_; 
v_pre_655_ = lean_ctor_get(v_pre_654_, 0);
if (lean_obj_tag(v_pre_655_) == 1)
{
lean_object* v_pre_656_; 
v_pre_656_ = lean_ctor_get(v_pre_655_, 0);
if (lean_obj_tag(v_pre_656_) == 0)
{
lean_object* v_arg_657_; lean_object* v_arg_658_; lean_object* v_us_659_; lean_object* v_str_660_; lean_object* v_str_661_; lean_object* v_str_662_; lean_object* v_str_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v_arg_657_ = lean_ctor_get(v_fn_637_, 1);
lean_inc_ref(v_arg_657_);
v_arg_658_ = lean_ctor_get(v_fn_650_, 1);
lean_inc_ref(v_arg_658_);
v_us_659_ = lean_ctor_get(v_fn_651_, 1);
v_str_660_ = lean_ctor_get(v_declName_652_, 1);
v_str_661_ = lean_ctor_get(v_pre_653_, 1);
v_str_662_ = lean_ctor_get(v_pre_654_, 1);
v_str_663_ = lean_ctor_get(v_pre_655_, 1);
v___x_664_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_665_ = lean_string_dec_eq(v_str_663_, v___x_664_);
if (v___x_665_ == 0)
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
else
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_667_ = lean_string_dec_eq(v_str_662_, v___x_666_);
if (v___x_667_ == 0)
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
else
{
lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_668_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v___x_669_ = lean_string_dec_eq(v_str_661_, v___x_668_);
if (v___x_669_ == 0)
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
else
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__2));
v___x_671_ = lean_string_dec_eq(v_str_660_, v___x_670_);
if (v___x_671_ == 0)
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
else
{
if (lean_obj_tag(v_us_659_) == 1)
{
lean_object* v_tail_672_; 
v_tail_672_ = lean_ctor_get(v_us_659_, 1);
if (lean_obj_tag(v_tail_672_) == 0)
{
lean_object* v_head_673_; lean_object* v___x_674_; uint8_t v___x_675_; lean_object* v___y_676_; uint8_t v___y_677_; 
v_head_673_ = lean_ctor_get(v_us_659_, 0);
lean_inc(v_head_673_);
v___x_674_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__1);
v___x_675_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_674_, v___x_675_, v_pre_656_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
if (v___y_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___y_681_; uint8_t v___y_682_; 
lean_inc(v___y_676_);
v___x_678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_678_, 0, v___y_676_);
v___x_679_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__2));
v___x_680_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTermWithHoles(v_arg_613_, v___x_678_, v___x_679_, v___x_671_, v___x_680_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_object* v_fst_683_; lean_object* v_snd_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_747_; 
v_fst_683_ = lean_ctor_get(v___y_681_, 0);
v_snd_684_ = lean_ctor_get(v___y_681_, 1);
v_isSharedCheck_747_ = !lean_is_exclusive(v___y_681_);
if (v_isSharedCheck_747_ == 0)
{
v___x_686_ = v___y_681_;
v_isShared_687_ = v_isSharedCheck_747_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_snd_684_);
lean_inc(v_fst_683_);
lean_dec(v___y_681_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_747_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v_00_u03c6_692_; lean_object* v_h_u03c6_693_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___y_737_; uint8_t v___y_738_; 
v___x_688_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__4));
lean_inc_ref(v_us_659_);
v___x_689_ = l_Lean_mkConst(v___x_688_, v_us_659_);
lean_inc(v___y_676_);
lean_inc_ref(v_arg_657_);
lean_inc_ref(v_arg_658_);
v___x_690_ = l_Lean_mkApp3(v___x_689_, v_arg_658_, v_arg_657_, v___y_676_);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___x_690_, v___x_680_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
if (lean_obj_tag(v___y_737_) == 1)
{
lean_object* v_val_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_val_739_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___y_737_, 1);
v___x_740_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__12));
lean_inc_ref_n(v_us_659_, 2);
v___x_741_ = l_Lean_mkConst(v___x_740_, v_us_659_);
lean_inc_ref_n(v_arg_657_, 2);
lean_inc_ref_n(v_arg_658_, 2);
v___x_742_ = l_Lean_mkApp5(v___x_741_, v_arg_658_, v___y_676_, v_arg_657_, v_val_739_, v_fst_683_);
v___x_743_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__14));
v___x_744_ = l_Lean_mkConst(v___x_743_, v_us_659_);
v___x_745_ = l_Lean_mkAppB(v___x_744_, v_arg_658_, v_arg_657_);
v_00_u03c6_692_ = v___x_745_;
v_h_u03c6_693_ = v___x_742_;
v___y_694_ = v_a_615_;
v___y_695_ = v_a_618_;
v___y_696_ = v_a_619_;
v___y_697_ = v_a_620_;
v___y_698_ = v_a_621_;
goto v___jp_691_;
}
else
{
lean_dec(v___y_737_);
v_00_u03c6_692_ = v___y_676_;
v_h_u03c6_693_ = v_fst_683_;
v___y_694_ = v_a_615_;
v___y_695_ = v_a_618_;
v___y_696_ = v_a_619_;
v___y_697_ = v_a_620_;
v___y_698_ = v_a_621_;
goto v___jp_691_;
}
}
else
{
uint8_t v_tag_746_; 
lean_del_object(v___x_686_);
lean_dec(v_snd_684_);
lean_dec(v_fst_683_);
lean_dec(v___y_676_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec_ref(v_P_611_);
v_tag_746_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_746_};
return _res;
}
v___jp_691_:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___y_702_; uint8_t v___y_703_; 
v___x_699_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__6));
lean_inc_ref(v_us_659_);
v___x_700_ = l_Lean_mkConst(v___x_699_, v_us_659_);
lean_inc_ref(v_arg_657_);
lean_inc_ref(v_arg_658_);
lean_inc_ref(v_00_u03c6_692_);
v___x_701_ = l_Lean_mkApp3(v___x_700_, v_00_u03c6_692_, v_arg_658_, v_arg_657_);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___x_701_, v___x_680_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
if (lean_obj_tag(v___y_702_) == 1)
{
lean_object* v_val_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
v_val_704_ = lean_ctor_get(v___y_702_, 0);
lean_inc(v_val_704_);
lean_dec_ref_known(v___y_702_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_pushGoals___redArg(v_snd_684_, v___y_694_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
lean_object* v_toCold_707_; lean_object* v_options_708_; lean_object* v_inheritedTraceOptions_709_; uint8_t v_hasTrace_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
lean_dec(v___y_705_);
v_toCold_707_ = lean_ctor_get(v___y_697_, 0);
v_options_708_ = lean_ctor_get(v_toCold_707_, 2);
v_inheritedTraceOptions_709_ = lean_ctor_get(v_toCold_707_, 11);
v_hasTrace_710_ = lean_ctor_get_uint8(v_options_708_, sizeof(void*)*1);
v___x_711_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__8));
lean_inc_ref(v_us_659_);
v___x_712_ = l_Lean_mkConst(v___x_711_, v_us_659_);
lean_inc_ref(v_arg_638_);
lean_inc_ref(v_arg_657_);
lean_inc_ref(v_P_611_);
lean_inc_ref(v_arg_658_);
v___x_713_ = l_Lean_mkApp7(v___x_712_, v_arg_658_, v_00_u03c6_692_, v_P_611_, v_arg_657_, v_arg_638_, v_val_704_, v_h_u03c6_693_);
if (v_hasTrace_710_ == 0)
{
lean_del_object(v___x_686_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref_known(v_p_631_, 2);
lean_dec_ref(v_P_611_);
v___y_640_ = v___x_713_;
goto v___jp_639_;
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_714_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_715_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11);
v___x_716_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_709_, v_options_708_, v___x_715_);
if (v___x_716_ == 0)
{
lean_del_object(v___x_686_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref_known(v_p_631_, 2);
lean_dec_ref(v_P_611_);
v___y_640_ = v___x_713_;
goto v___jp_639_;
}
else
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_717_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__10);
v___x_718_ = l_Lean_MessageData_ofExpr(v_p_631_);
if (v_isShared_687_ == 0)
{
lean_ctor_set_tag(v___x_686_, 8);
lean_ctor_set(v___x_686_, 1, v___x_718_);
lean_ctor_set(v___x_686_, 0, v___x_717_);
v___x_720_ = v___x_686_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v___x_718_);
v___x_720_ = v_reuseFailAlloc_733_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v___x_721_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_720_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
v___x_723_ = l_Lean_MessageData_ofExpr(v_arg_657_);
v___x_724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_722_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15);
v___x_726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
lean_inc_ref(v_arg_638_);
v___x_727_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_head_673_, v_arg_658_, v_P_611_, v_arg_638_);
v___x_728_ = l_Lean_MessageData_ofExpr(v___x_727_);
v___x_729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_726_);
lean_ctor_set(v___x_729_, 1, v___x_728_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(v___x_714_, v___x_729_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
lean_dec(v___y_730_);
v___y_640_ = v___x_713_;
goto v___jp_639_;
}
else
{
uint8_t v_tag_732_; 
lean_dec_ref(v___x_713_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_del_object(v___x_629_);
v_tag_732_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_732_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_734_; 
lean_dec(v_val_704_);
lean_dec_ref(v_h_u03c6_693_);
lean_dec_ref(v_00_u03c6_692_);
lean_del_object(v___x_686_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec_ref(v_P_611_);
v_tag_734_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_734_};
return _res;
}
}
else
{
uint8_t v_tag_735_; 
lean_dec(v___y_702_);
lean_dec_ref(v_h_u03c6_693_);
lean_dec_ref(v_00_u03c6_692_);
lean_del_object(v___x_686_);
lean_dec(v_snd_684_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec_ref(v_P_611_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_680_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_736_; 
lean_dec_ref(v_h_u03c6_693_);
lean_dec_ref(v_00_u03c6_692_);
lean_del_object(v___x_686_);
lean_dec(v_snd_684_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec_ref(v_P_611_);
v_tag_736_ = 1;
struct lean_results_1 _res = {v___y_702_, v_tag_736_};
return _res;
}
}
}
}
else
{
uint8_t v___x_748_; 
lean_dec(v___y_676_);
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec_ref(v_P_611_);
v___x_748_ = l_Lean_Exception_isInterrupt(v___y_681_);
if (v___x_748_ == 0)
{
uint8_t v___x_749_; 
lean_inc(v___y_681_);
v___x_749_ = l_Lean_Exception_isRuntime(v___y_681_);
if (v___x_749_ == 0)
{
uint8_t v_tag_750_; 
lean_dec(v___y_681_);
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_680_, v_tag_750_};
return _res;
}
else
{
uint8_t v_tag_751_; 
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_751_};
return _res;
}
}
else
{
uint8_t v_tag_752_; 
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_752_};
return _res;
}
}
}
else
{
uint8_t v_tag_753_; 
lean_dec(v_head_673_);
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_676_, v_tag_753_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_658_);
lean_dec_ref(v_arg_657_);
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
else
{
lean_dec_ref(v_arg_638_);
lean_del_object(v___x_635_);
lean_dec(v_uniq_633_);
lean_dec(v_name_632_);
lean_dec_ref_known(v_p_631_, 2);
lean_del_object(v___x_629_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
v___jp_639_:
{
lean_object* v___x_642_; 
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 2, v_arg_638_);
v___x_642_ = v___x_635_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_name_632_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_uniq_633_);
lean_ctor_set(v_reuseFailAlloc_649_, 2, v_arg_638_);
v___x_642_ = v_reuseFailAlloc_649_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_643_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_642_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
lean_ctor_set(v___x_644_, 1, v___y_640_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 0, v___x_644_);
v___x_646_ = v___x_629_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_644_);
v___x_646_ = v_reuseFailAlloc_648_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
uint8_t v_tag_647_; 
v_tag_647_ = 0;
struct lean_results_1 _res = {v___x_646_, v_tag_647_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_p_631_);
lean_del_object(v___x_629_);
lean_dec(v_val_627_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
goto v___jp_623_;
}
}
}
else
{
lean_object* v___x_757_; 
lean_dec(v___x_626_);
lean_dec(v_arg_613_);
lean_dec_ref(v_P_611_);
v___x_757_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__18);
return l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0(v___x_757_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
}
v___jp_623_:
{
lean_object* v___x_624_; uint8_t v_tag_625_; 
v___x_624_ = lean_box(0);
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___boxed(lean_object* v_P_760_, lean_object* v_QR_761_, lean_object* v_arg_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v_res_772_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure(v_P_760_, v_QR_761_, v_arg_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
v_res_772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_772_, 0, _res.v0);
}
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
return v_res_772_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3(void){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__2));
v___x_783_ = l_Lean_stringToMessageData(v___x_782_);
return v___x_783_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6(void){
_start:
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_786_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__5));
v___x_787_ = lean_unsigned_to_nat(36u);
v___x_788_ = lean_unsigned_to_nat(73u);
v___x_789_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__4));
v___x_790_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15));
v___x_791_ = l_mkPanicMessageWithDecl(v___x_790_, v___x_789_, v___x_788_, v___x_787_, v___x_786_);
return v___x_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall(lean_object* v_P_792_, lean_object* v_00_u03a8_793_, lean_object* v_arg_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_00_u03a8_793_);
if (lean_obj_tag(v___x_807_) == 1)
{
lean_object* v_val_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_914_; 
v_val_808_ = lean_ctor_get(v___x_807_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_914_ == 0)
{
v___x_810_ = v___x_807_;
v_isShared_811_ = v_isSharedCheck_914_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_val_808_);
lean_dec(v___x_807_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_914_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_p_812_; 
v_p_812_ = lean_ctor_get(v_val_808_, 2);
lean_inc_ref(v_p_812_);
if (lean_ptr_tag(v_p_812_) == 5)
{
lean_object* v_fn_813_; 
v_fn_813_ = lean_ctor_get(v_p_812_, 0);
if (lean_ptr_tag(v_fn_813_) == 5)
{
lean_object* v_fn_814_; 
v_fn_814_ = lean_ctor_get(v_fn_813_, 0);
if (lean_ptr_tag(v_fn_814_) == 5)
{
lean_object* v_fn_815_; 
v_fn_815_ = lean_ctor_get(v_fn_814_, 0);
if (lean_ptr_tag(v_fn_815_) == 4)
{
lean_object* v_declName_816_; 
v_declName_816_ = lean_ctor_get(v_fn_815_, 0);
if (lean_obj_tag(v_declName_816_) == 1)
{
lean_object* v_pre_817_; 
v_pre_817_ = lean_ctor_get(v_declName_816_, 0);
if (lean_obj_tag(v_pre_817_) == 1)
{
lean_object* v_pre_818_; 
v_pre_818_ = lean_ctor_get(v_pre_817_, 0);
if (lean_obj_tag(v_pre_818_) == 1)
{
lean_object* v_pre_819_; 
v_pre_819_ = lean_ctor_get(v_pre_818_, 0);
if (lean_obj_tag(v_pre_819_) == 1)
{
lean_object* v_pre_820_; 
v_pre_820_ = lean_ctor_get(v_pre_819_, 0);
if (lean_obj_tag(v_pre_820_) == 0)
{
lean_object* v_name_821_; lean_object* v_uniq_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_912_; 
v_name_821_ = lean_ctor_get(v_val_808_, 0);
v_uniq_822_ = lean_ctor_get(v_val_808_, 1);
v_isSharedCheck_912_ = !lean_is_exclusive(v_val_808_);
if (v_isSharedCheck_912_ == 0)
{
lean_object* v_unused_913_; 
v_unused_913_ = lean_ctor_get(v_val_808_, 2);
lean_dec(v_unused_913_);
v___x_824_ = v_val_808_;
v_isShared_825_ = v_isSharedCheck_912_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_uniq_822_);
lean_inc(v_name_821_);
lean_dec(v_val_808_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_912_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v_arg_826_; lean_object* v_arg_827_; lean_object* v_arg_828_; lean_object* v_us_829_; lean_object* v_str_830_; lean_object* v_str_831_; lean_object* v_str_832_; lean_object* v_str_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
v_arg_826_ = lean_ctor_get(v_p_812_, 1);
v_arg_827_ = lean_ctor_get(v_fn_813_, 1);
lean_inc_ref(v_arg_827_);
v_arg_828_ = lean_ctor_get(v_fn_814_, 1);
v_us_829_ = lean_ctor_get(v_fn_815_, 1);
v_str_830_ = lean_ctor_get(v_declName_816_, 1);
v_str_831_ = lean_ctor_get(v_pre_817_, 1);
v_str_832_ = lean_ctor_get(v_pre_818_, 1);
v_str_833_ = lean_ctor_get(v_pre_819_, 1);
v___x_834_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_835_ = lean_string_dec_eq(v_str_833_, v___x_834_);
if (v___x_835_ == 0)
{
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
else
{
lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_836_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_837_ = lean_string_dec_eq(v_str_832_, v___x_836_);
if (v___x_837_ == 0)
{
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
else
{
lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_838_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v___x_839_ = lean_string_dec_eq(v_str_831_, v___x_838_);
if (v___x_839_ == 0)
{
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
else
{
lean_object* v___x_840_; uint8_t v___x_841_; 
v___x_840_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__0));
v___x_841_ = lean_string_dec_eq(v_str_830_, v___x_840_);
if (v___x_841_ == 0)
{
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
else
{
if (lean_obj_tag(v_us_829_) == 1)
{
lean_object* v_tail_842_; 
v_tail_842_ = lean_ctor_get(v_us_829_, 1);
lean_inc(v_tail_842_);
if (lean_obj_tag(v_tail_842_) == 1)
{
lean_object* v_tail_843_; 
v_tail_843_ = lean_ctor_get(v_tail_842_, 1);
if (lean_obj_tag(v_tail_843_) == 0)
{
lean_object* v_head_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_910_; 
v_head_844_ = lean_ctor_get(v_tail_842_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v_tail_842_);
if (v_isSharedCheck_910_ == 0)
{
lean_object* v_unused_911_; 
v_unused_911_ = lean_ctor_get(v_tail_842_, 1);
lean_dec(v_unused_911_);
v___x_846_ = v_tail_842_;
v_isShared_847_ = v_isSharedCheck_910_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_head_844_);
lean_dec(v_tail_842_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_910_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_849_; 
lean_inc_ref(v_arg_828_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v_arg_828_);
v___x_849_ = v___x_810_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_arg_828_);
v___x_849_ = v_reuseFailAlloc_909_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___y_852_; uint8_t v___y_853_; 
v___x_850_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__2));
v___x_851_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTermWithHoles(v_arg_794_, v___x_849_, v___x_850_, v___x_841_, v___x_851_, v_a_795_, v_a_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
if (v___y_853_ == 0)
{
lean_object* v_fst_854_; lean_object* v_snd_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_903_; 
v_fst_854_ = lean_ctor_get(v___y_852_, 0);
v_snd_855_ = lean_ctor_get(v___y_852_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v___y_852_);
if (v_isSharedCheck_903_ == 0)
{
v___x_857_ = v___y_852_;
v_isShared_858_ = v_isSharedCheck_903_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_snd_855_);
lean_inc(v_fst_854_);
lean_dec(v___y_852_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_903_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___y_859_; uint8_t v___y_860_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_pushGoals___redArg(v_snd_855_, v_a_796_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v_toCold_861_; lean_object* v_options_862_; lean_object* v_inheritedTraceOptions_863_; uint8_t v_hasTrace_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
lean_dec(v___y_859_);
v_toCold_861_ = lean_ctor_get(v_a_801_, 0);
v_options_862_ = lean_ctor_get(v_toCold_861_, 2);
v_inheritedTraceOptions_863_ = lean_ctor_get(v_toCold_861_, 11);
v_hasTrace_864_ = lean_ctor_get_uint8(v_options_862_, sizeof(void*)*1);
v___x_865_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__1));
lean_inc_ref(v_us_829_);
v___x_866_ = l_Lean_mkConst(v___x_865_, v_us_829_);
lean_inc_n(v_fst_854_, 2);
lean_inc_ref(v_P_792_);
lean_inc_ref_n(v_arg_826_, 2);
lean_inc_ref(v_arg_827_);
lean_inc_ref(v_arg_828_);
v___x_867_ = l_Lean_mkApp5(v___x_866_, v_arg_828_, v_arg_827_, v_arg_826_, v_P_792_, v_fst_854_);
v___x_868_ = lean_unsigned_to_nat(1u);
v___x_869_ = lean_mk_empty_array_with_capacity(v___x_868_);
v___x_870_ = lean_array_push(v___x_869_, v_fst_854_);
v___x_871_ = l_Lean_Expr_beta(v_arg_826_, v___x_870_);
if (v_hasTrace_864_ == 0)
{
lean_dec(v_fst_854_);
lean_del_object(v___x_846_);
lean_dec(v_head_844_);
lean_dec_ref(v_arg_827_);
lean_dec_ref_known(v_p_812_, 2);
lean_dec_ref(v_P_792_);
goto v___jp_872_;
}
else
{
lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_882_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__4_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_883_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__11);
v___x_884_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_863_, v_options_862_, v___x_883_);
if (v___x_884_ == 0)
{
lean_dec(v_fst_854_);
lean_del_object(v___x_846_);
lean_dec(v_head_844_);
lean_dec_ref(v_arg_827_);
lean_dec_ref_known(v_p_812_, 2);
lean_dec_ref(v_P_792_);
goto v___jp_872_;
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_888_; 
v___x_885_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__3);
v___x_886_ = l_Lean_MessageData_ofExpr(v_p_812_);
if (v_isShared_847_ == 0)
{
lean_ctor_set_tag(v___x_846_, 8);
lean_ctor_set(v___x_846_, 1, v___x_886_);
lean_ctor_set(v___x_846_, 0, v___x_885_);
v___x_888_ = v___x_846_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_885_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v___x_886_);
v___x_888_ = v_reuseFailAlloc_901_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___y_898_; uint8_t v___y_899_; 
v___x_889_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_888_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = l_Lean_MessageData_ofExpr(v_fst_854_);
v___x_892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_890_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___x_893_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__15);
v___x_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_892_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
lean_inc_ref(v___x_871_);
v___x_895_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_head_844_, v_arg_827_, v_P_792_, v___x_871_);
v___x_896_ = l_Lean_MessageData_ofExpr(v___x_895_);
v___x_897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_894_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__1___redArg(v___x_882_, v___x_897_, v_a_799_, v_a_800_, v_a_801_, v_a_802_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
if (v___y_899_ == 0)
{
lean_dec(v___y_898_);
goto v___jp_872_;
}
else
{
uint8_t v_tag_900_; 
lean_dec_ref(v___x_871_);
lean_dec_ref(v___x_867_);
lean_del_object(v___x_857_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
v_tag_900_ = 1;
struct lean_results_1 _res = {v___y_898_, v_tag_900_};
return _res;
}
}
}
}
v___jp_872_:
{
lean_object* v___x_874_; 
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 2, v___x_871_);
v___x_874_ = v___x_824_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_name_821_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_uniq_822_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v___x_871_);
v___x_874_ = v_reuseFailAlloc_881_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_874_);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 1, v___x_867_);
lean_ctor_set(v___x_857_, 0, v___x_875_);
v___x_877_ = v___x_857_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_875_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_867_);
v___x_877_ = v_reuseFailAlloc_880_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
lean_object* v___x_878_; uint8_t v_tag_879_; 
v___x_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_902_; 
lean_del_object(v___x_857_);
lean_dec(v_fst_854_);
lean_del_object(v___x_846_);
lean_dec(v_head_844_);
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_dec_ref(v_P_792_);
v_tag_902_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_902_};
return _res;
}
}
}
else
{
uint8_t v___x_904_; 
lean_del_object(v___x_846_);
lean_dec(v_head_844_);
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_dec_ref(v_P_792_);
v___x_904_ = l_Lean_Exception_isInterrupt(v___y_852_);
if (v___x_904_ == 0)
{
uint8_t v___x_905_; 
lean_inc(v___y_852_);
v___x_905_ = l_Lean_Exception_isRuntime(v___y_852_);
if (v___x_905_ == 0)
{
uint8_t v_tag_906_; 
lean_dec(v___y_852_);
v_tag_906_ = 0;
struct lean_results_1 _res = {v___x_851_, v_tag_906_};
return _res;
}
else
{
uint8_t v_tag_907_; 
v_tag_907_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_907_};
return _res;
}
}
else
{
uint8_t v_tag_908_; 
v_tag_908_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_908_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_tail_842_, 2);
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec(v_tail_842_);
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref(v_arg_827_);
lean_del_object(v___x_824_);
lean_dec(v_uniq_822_);
lean_dec(v_name_821_);
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref_known(v_p_812_, 2);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
else
{
lean_dec_ref(v_p_812_);
lean_del_object(v___x_810_);
lean_dec(v_val_808_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
goto v___jp_804_;
}
}
}
else
{
lean_object* v___x_915_; 
lean_dec(v___x_807_);
lean_dec(v_arg_794_);
lean_dec_ref(v_P_792_);
v___x_915_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___closed__6);
return l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure_spec__0(v___x_915_, v_a_795_, v_a_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_);
}
v___jp_804_:
{
lean_object* v___x_805_; uint8_t v_tag_806_; 
v___x_805_ = lean_box(0);
v_tag_806_ = 0;
struct lean_results_1 _res = {v___x_805_, v_tag_806_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall___boxed(lean_object* v_P_918_, lean_object* v_00_u03a8_919_, lean_object* v_arg_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_){
_start:
{
lean_object* v_res_930_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall(v_P_918_, v_00_u03a8_919_, v_arg_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_);
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
lean_dec(v_a_928_);
lean_dec_ref(v_a_927_);
lean_dec(v_a_926_);
lean_dec_ref(v_a_925_);
lean_dec(v_a_924_);
lean_dec_ref(v_a_923_);
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
return v_res_930_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_931_ = lean_box(0);
v___x_932_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v___x_931_);
return v___x_933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg(){
_start:
{
lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_935_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___closed__0);
v_tag_936_ = 1;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg___boxed(lean_object* v___y_937_){
_start:
{
lean_object* v_res_938_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
v_res_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_938_, 0, _res.v0);
}
return v_res_938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0(lean_object* v_00_u03b1_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___boxed(lean_object* v_00_u03b1_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0(v_00_u03b1_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_961_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3(lean_object* v_msg_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___f_973_; lean_object* v___x_4638__overap_974_; lean_object* v___x_975_; 
v___f_973_ = ((lean_object*)(l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___closed__0));
v___x_4638__overap_974_ = lean_panic_fn_borrowed(v___f_973_, v_msg_963_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
lean_inc(v___y_969_);
lean_inc_ref(v___y_968_);
lean_inc(v___y_967_);
lean_inc_ref(v___y_966_);
lean_inc(v___y_965_);
lean_inc_ref(v___y_964_);
v___x_975_ = lean_apply_9(v___x_4638__overap_974_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_975_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_975_);
lean_dec_ref(v___x_975_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3___boxed(lean_object* v_msg_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
lean_object* v_res_986_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3(v_msg_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
return v_res_986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0(lean_object* v_x_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
lean_object* v___x_997_; 
lean_inc(v___y_991_);
lean_inc_ref(v___y_990_);
lean_inc(v___y_989_);
lean_inc_ref(v___y_988_);
v___x_997_ = lean_apply_9(v_x_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_997_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_997_);
lean_dec_ref(v___x_997_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0___boxed(lean_object* v_x_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_res_1008_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0(v_x_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_);
v_res_1008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1008_, 0, _res.v0);
}
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
return v_res_1008_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(lean_object* v_mvarId_1009_, lean_object* v_x_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v___f_1020_; lean_object* v___y_1021_; uint8_t v___y_1022_; 
lean_inc(v___y_1014_);
lean_inc_ref(v___y_1013_);
lean_inc(v___y_1012_);
lean_inc_ref(v___y_1011_);
v___f_1020_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1020_, 0, v_x_1010_);
lean_closure_set(v___f_1020_, 1, v___y_1011_);
lean_closure_set(v___f_1020_, 2, v___y_1012_);
lean_closure_set(v___f_1020_, 3, v___y_1013_);
lean_closure_set(v___f_1020_, 4, v___y_1014_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1009_, v___f_1020_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
if (v___y_1022_ == 0)
{
struct lean_results_1 _res = {v___y_1021_, v___y_1022_};
return _res;
}
else
{
uint8_t v_tag_1023_; 
v_tag_1023_ = 1;
struct lean_results_1 _res = {v___y_1021_, v_tag_1023_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg___boxed(lean_object* v_mvarId_1024_, lean_object* v_x_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(v_mvarId_1024_, v_x_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v_res_1035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1035_, 0, _res.v0);
}
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
return v_res_1035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4(lean_object* v_00_u03b1_1036_, lean_object* v_mvarId_1037_, lean_object* v_x_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(v_mvarId_1037_, v_x_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___boxed(lean_object* v_00_u03b1_1050_, lean_object* v_mvarId_1051_, lean_object* v_x_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
lean_object* v_res_1062_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4(v_00_u03b1_1050_, v_mvarId_1051_, v_x_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v_res_1062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1062_, 0, _res.v0);
}
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0(lean_object* v___x_1065_, lean_object* v___x_1066_, lean_object* v___x_1067_, lean_object* v___x_1068_, lean_object* v___x_1069_, lean_object* v___x_1070_, lean_object* v___x_1071_, lean_object* v_fst_1072_, lean_object* v_fst_1073_, lean_object* v___x_1074_, lean_object* v_snd_1075_, lean_object* v_snd_1076_, lean_object* v_hgoal_1077_){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1078_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__0));
v___x_1079_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0___closed__1));
v___x_1080_ = l_Lean_Name_mkStr5(v___x_1065_, v___x_1066_, v___x_1067_, v___x_1078_, v___x_1079_);
v___x_1081_ = l_Lean_mkConst(v___x_1080_, v___x_1068_);
lean_inc_ref(v___x_1071_);
lean_inc_ref_n(v___x_1070_, 2);
lean_inc(v___x_1069_);
v___x_1082_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v___x_1069_, v___x_1070_, v___x_1071_, v_fst_1072_);
v___x_1083_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v___x_1069_, v___x_1070_, v___x_1071_, v_fst_1073_);
v___x_1084_ = l_Lean_mkApp6(v___x_1081_, v___x_1070_, v___x_1082_, v___x_1083_, v___x_1074_, v_snd_1075_, v_hgoal_1077_);
v___x_1085_ = lean_apply_1(v_snd_1076_, v___x_1084_);
return v___x_1085_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1087_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__0));
v___x_1088_ = l_Lean_stringToMessageData(v___x_1087_);
return v___x_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1(lean_object* v___x_1089_, lean_object* v___x_1090_, lean_object* v___x_1091_, lean_object* v___x_1092_, lean_object* v___x_1093_, lean_object* v_as_1094_, size_t v_sz_1095_, size_t v_i_1096_, lean_object* v_b_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v_a_1108_; uint8_t v___x_1113_; 
v___x_1113_ = lean_usize_dec_lt(v_i_1096_, v_sz_1095_);
if (v___x_1113_ == 0)
{
uint8_t v_tag_1114_; 
lean_dec_ref(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
v_tag_1114_ = 0;
struct lean_results_1 _res = {v_b_1097_, v_tag_1114_};
return _res;
}
else
{
lean_object* v_fst_1115_; lean_object* v_snd_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1161_; 
v_fst_1115_ = lean_ctor_get(v_b_1097_, 0);
v_snd_1116_ = lean_ctor_get(v_b_1097_, 1);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_b_1097_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1118_ = v_b_1097_;
v_isShared_1119_ = v_isSharedCheck_1161_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_snd_1116_);
lean_inc(v_fst_1115_);
lean_dec(v_b_1097_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1161_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v_val_1124_; lean_object* v_a_1135_; lean_object* v___y_1136_; uint8_t v___y_1137_; 
v___x_1120_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_1121_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1122_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v_a_1135_ = lean_array_uget_borrowed(v_as_1094_, v_i_1096_);
lean_inc(v_a_1135_);
lean_inc(v_fst_1115_);
lean_inc_ref(v___x_1092_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful(v___x_1092_, v_fst_1115_, v_a_1135_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
if (!lean_is_scalar(v___y_1136_))
{
lean_object* v_val_1159_; 
lean_del_object(v___x_1118_);
v_val_1159_ = lean_ctor_get(v___y_1136_, 0);
lean_inc(v_val_1159_);
lean_dec_ref_known(v___y_1136_, 1);
v_val_1124_ = v_val_1159_;
goto v___jp_1123_;
}
else
{
lean_object* v___y_1138_; uint8_t v___y_1139_; 
lean_inc(v_a_1135_);
lean_inc(v_fst_1115_);
lean_inc_ref(v___x_1092_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure(v___x_1092_, v_fst_1115_, v_a_1135_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
if (!lean_is_scalar(v___y_1138_))
{
lean_object* v_val_1157_; 
lean_del_object(v___x_1118_);
v_val_1157_ = lean_ctor_get(v___y_1138_, 0);
lean_inc(v_val_1157_);
lean_dec_ref_known(v___y_1138_, 1);
v_val_1124_ = v_val_1157_;
goto v___jp_1123_;
}
else
{
lean_object* v___y_1140_; uint8_t v___y_1141_; 
lean_inc(v_a_1135_);
lean_inc(v_fst_1115_);
lean_inc_ref(v___x_1092_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall(v___x_1092_, v_fst_1115_, v_a_1135_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v___y_1140_ = _res.v0;
v___y_1141_ = _res.v1;
}
if (v___y_1141_ == 0)
{
if (!lean_is_scalar(v___y_1140_))
{
lean_object* v_val_1155_; 
lean_del_object(v___x_1118_);
v_val_1155_ = lean_ctor_get(v___y_1140_, 0);
lean_inc(v_val_1155_);
lean_dec_ref_known(v___y_1140_, 1);
v_val_1124_ = v_val_1155_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___y_1149_; uint8_t v___y_1150_; 
v___x_1142_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1);
lean_inc(v_fst_1115_);
v___x_1143_ = l_Lean_MessageData_ofExpr(v_fst_1115_);
v___x_1144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_1146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1144_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
lean_inc(v_a_1135_);
v___x_1147_ = l_Lean_MessageData_ofSyntax(v_a_1135_);
v___x_1148_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1146_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v___x_1148_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
if (v___y_1150_ == 0)
{
lean_object* v___x_1152_; 
lean_dec(v___y_1149_);
if (v_isShared_1119_ == 0)
{
v___x_1152_ = v___x_1118_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_fst_1115_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v_snd_1116_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
v_a_1108_ = v___x_1152_;
goto v___jp_1107_;
}
}
else
{
uint8_t v_tag_1154_; 
lean_del_object(v___x_1118_);
lean_dec(v_snd_1116_);
lean_dec(v_fst_1115_);
lean_dec_ref(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
v_tag_1154_ = 1;
struct lean_results_1 _res = {v___y_1149_, v_tag_1154_};
return _res;
}
}
}
else
{
uint8_t v_tag_1156_; 
lean_del_object(v___x_1118_);
lean_dec(v_snd_1116_);
lean_dec(v_fst_1115_);
lean_dec_ref(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1140_, v_tag_1156_};
return _res;
}
}
}
else
{
uint8_t v_tag_1158_; 
lean_del_object(v___x_1118_);
lean_dec(v_snd_1116_);
lean_dec(v_fst_1115_);
lean_dec_ref(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
v_tag_1158_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1158_};
return _res;
}
}
}
else
{
uint8_t v_tag_1160_; 
lean_del_object(v___x_1118_);
lean_dec(v_snd_1116_);
lean_dec(v_fst_1115_);
lean_dec_ref(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
v_tag_1160_ = 1;
struct lean_results_1 _res = {v___y_1136_, v_tag_1160_};
return _res;
}
v___jp_1123_:
{
lean_object* v_fst_1125_; lean_object* v_snd_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1134_; 
v_fst_1125_ = lean_ctor_get(v_val_1124_, 0);
v_snd_1126_ = lean_ctor_get(v_val_1124_, 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_val_1124_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1128_ = v_val_1124_;
v_isShared_1129_ = v_isSharedCheck_1134_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_snd_1126_);
lean_inc(v_fst_1125_);
lean_dec(v_val_1124_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1134_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___f_1130_; lean_object* v___x_1132_; 
lean_inc_ref(v___x_1093_);
lean_inc(v_fst_1125_);
lean_inc_ref(v___x_1092_);
lean_inc_ref(v___x_1091_);
lean_inc(v___x_1090_);
lean_inc(v___x_1089_);
v___f_1130_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0), 13, 12);
lean_closure_set(v___f_1130_, 0, v___x_1120_);
lean_closure_set(v___f_1130_, 1, v___x_1121_);
lean_closure_set(v___f_1130_, 2, v___x_1122_);
lean_closure_set(v___f_1130_, 3, v___x_1089_);
lean_closure_set(v___f_1130_, 4, v___x_1090_);
lean_closure_set(v___f_1130_, 5, v___x_1091_);
lean_closure_set(v___f_1130_, 6, v___x_1092_);
lean_closure_set(v___f_1130_, 7, v_fst_1115_);
lean_closure_set(v___f_1130_, 8, v_fst_1125_);
lean_closure_set(v___f_1130_, 9, v___x_1093_);
lean_closure_set(v___f_1130_, 10, v_snd_1126_);
lean_closure_set(v___f_1130_, 11, v_snd_1116_);
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 1, v___f_1130_);
v___x_1132_ = v___x_1128_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_fst_1125_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___f_1130_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
v_a_1108_ = v___x_1132_;
goto v___jp_1107_;
}
}
}
}
}
v___jp_1107_:
{
size_t v___x_1109_; size_t v___x_1110_; 
v___x_1109_ = ((size_t)1ULL);
v___x_1110_ = lean_usize_add(v_i_1096_, v___x_1109_);
v_i_1096_ = v___x_1110_;
v_b_1097_ = v_a_1108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___boxed(lean_object** _args){
lean_object* v___x_1162_ = _args[0];
lean_object* v___x_1163_ = _args[1];
lean_object* v___x_1164_ = _args[2];
lean_object* v___x_1165_ = _args[3];
lean_object* v___x_1166_ = _args[4];
lean_object* v_as_1167_ = _args[5];
lean_object* v_sz_1168_ = _args[6];
lean_object* v_i_1169_ = _args[7];
lean_object* v_b_1170_ = _args[8];
lean_object* v___y_1171_ = _args[9];
lean_object* v___y_1172_ = _args[10];
lean_object* v___y_1173_ = _args[11];
lean_object* v___y_1174_ = _args[12];
lean_object* v___y_1175_ = _args[13];
lean_object* v___y_1176_ = _args[14];
lean_object* v___y_1177_ = _args[15];
lean_object* v___y_1178_ = _args[16];
lean_object* v___y_1179_ = _args[17];
_start:
{
size_t v_sz_boxed_1180_; size_t v_i_boxed_1181_; lean_object* v_res_1182_; 
v_sz_boxed_1180_ = lean_unbox_usize(v_sz_1168_);
lean_dec(v_sz_1168_);
v_i_boxed_1181_ = lean_unbox_usize(v_i_1169_);
lean_dec(v_i_1169_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1(v___x_1162_, v___x_1163_, v___x_1164_, v___x_1165_, v___x_1166_, v_as_1167_, v_sz_boxed_1180_, v_i_boxed_1181_, v_b_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
v_res_1182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1182_, 0, _res.v0);
}
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec_ref(v_as_1167_);
return v_res_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7___redArg(lean_object* v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_, lean_object* v_x_1186_){
_start:
{
lean_object* v_ks_1187_; lean_object* v_vs_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1212_; 
v_ks_1187_ = lean_ctor_get(v_x_1183_, 0);
v_vs_1188_ = lean_ctor_get(v_x_1183_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_x_1183_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1190_ = v_x_1183_;
v_isShared_1191_ = v_isSharedCheck_1212_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_vs_1188_);
lean_inc(v_ks_1187_);
lean_dec(v_x_1183_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1212_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v___x_1192_; uint8_t v___x_1193_; 
v___x_1192_ = lean_array_get_size(v_ks_1187_);
v___x_1193_ = lean_nat_dec_lt(v_x_1184_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
lean_dec(v_x_1184_);
v___x_1194_ = lean_array_push(v_ks_1187_, v_x_1185_);
v___x_1195_ = lean_array_push(v_vs_1188_, v_x_1186_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 1, v___x_1195_);
lean_ctor_set(v___x_1190_, 0, v___x_1194_);
v___x_1197_ = v___x_1190_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
else
{
lean_object* v_k_x27_1199_; uint8_t v___x_1200_; 
v_k_x27_1199_ = lean_array_fget_borrowed(v_ks_1187_, v_x_1184_);
v___x_1200_ = l_Lean_instBEqMVarId_beq(v_x_1185_, v_k_x27_1199_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1202_; 
if (v_isShared_1191_ == 0)
{
v___x_1202_ = v___x_1190_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_ks_1187_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_vs_1188_);
v___x_1202_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = lean_unsigned_to_nat(1u);
v___x_1204_ = lean_nat_add(v_x_1184_, v___x_1203_);
lean_dec(v_x_1184_);
v_x_1183_ = v___x_1202_;
v_x_1184_ = v___x_1204_;
goto _start;
}
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1207_ = lean_array_fset(v_ks_1187_, v_x_1184_, v_x_1185_);
v___x_1208_ = lean_array_fset(v_vs_1188_, v_x_1184_, v_x_1186_);
lean_dec(v_x_1184_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 1, v___x_1208_);
lean_ctor_set(v___x_1190_, 0, v___x_1207_);
v___x_1210_ = v___x_1190_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6___redArg(lean_object* v_n_1213_, lean_object* v_k_1214_, lean_object* v_v_1215_){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7___redArg(v_n_1213_, v___x_1216_, v_k_1214_, v_v_1215_);
return v___x_1217_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(lean_object* v_x_1219_, size_t v_x_1220_, size_t v_x_1221_, lean_object* v_x_1222_, lean_object* v_x_1223_){
_start:
{
if (lean_ptr_tag(v_x_1219_) == 0)
{
lean_object* v_es_1224_; size_t v___x_1225_; size_t v___x_1226_; lean_object* v_j_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_es_1224_ = lean_ctor_get(v_x_1219_, 0);
v___x_1225_ = ((size_t)31ULL);
v___x_1226_ = lean_usize_land(v_x_1220_, v___x_1225_);
v_j_1227_ = lean_usize_to_nat(v___x_1226_);
v___x_1228_ = lean_array_get_size(v_es_1224_);
v___x_1229_ = lean_nat_dec_lt(v_j_1227_, v___x_1228_);
if (v___x_1229_ == 0)
{
lean_dec(v_j_1227_);
lean_dec(v_x_1223_);
lean_dec(v_x_1222_);
return v_x_1219_;
}
else
{
lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1269_; 
lean_inc_ref(v_es_1224_);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_x_1219_);
if (v_isSharedCheck_1269_ == 0)
{
lean_object* v_unused_1270_; 
v_unused_1270_ = lean_ctor_get(v_x_1219_, 0);
lean_dec(v_unused_1270_);
v___x_1231_ = v_x_1219_;
v_isShared_1232_ = v_isSharedCheck_1269_;
goto v_resetjp_1230_;
}
else
{
lean_dec(v_x_1219_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1269_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v_xs_1233_; lean_object* v_v_1234_; lean_object* v___x_1235_; lean_object* v_xs_x27_1236_; lean_object* v___y_1238_; 
v_xs_1233_ = lean_ensure_exclusive_array(v_es_1224_);
v_v_1234_ = lean_array_fget_borrowed(v_xs_1233_, v_j_1227_);
v___x_1235_ = lean_box(0);
v_xs_x27_1236_ = lean_array_fset_exclusive_no_dec(v_xs_1233_, v_j_1227_, v___x_1235_);
switch(lean_obj_tag(v_v_1234_))
{
case 0:
{
lean_object* v_key_1243_; lean_object* v_val_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1254_; 
v_key_1243_ = lean_ctor_get(v_v_1234_, 0);
v_val_1244_ = lean_ctor_get(v_v_1234_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_v_1234_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1246_ = v_v_1234_;
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_val_1244_);
lean_inc(v_key_1243_);
lean_dec(v_v_1234_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
uint8_t v___x_1248_; 
v___x_1248_ = l_Lean_instBEqMVarId_beq(v_x_1222_, v_key_1243_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
lean_del_object(v___x_1246_);
v___x_1249_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1243_, v_val_1244_, v_x_1222_, v_x_1223_);
v___x_1250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
v___y_1238_ = v___x_1250_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1252_; 
lean_dec(v_val_1244_);
lean_dec(v_key_1243_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v_x_1223_);
lean_ctor_set(v___x_1246_, 0, v_x_1222_);
v___x_1252_ = v___x_1246_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_x_1222_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_x_1223_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
v___y_1238_ = v___x_1252_;
goto v___jp_1237_;
}
}
}
}
case 1:
{
lean_object* v_node_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1267_; 
v_node_1255_ = lean_ctor_get(v_v_1234_, 0);
v_isSharedCheck_1267_ = !lean_is_exclusive(v_v_1234_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1257_ = v_v_1234_;
v_isShared_1258_ = v_isSharedCheck_1267_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_node_1255_);
lean_dec(v_v_1234_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1267_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
size_t v___x_1259_; size_t v___x_1260_; size_t v___x_1261_; size_t v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1265_; 
v___x_1259_ = ((size_t)5ULL);
v___x_1260_ = lean_usize_shift_right(v_x_1220_, v___x_1259_);
v___x_1261_ = ((size_t)1ULL);
v___x_1262_ = lean_usize_add(v_x_1221_, v___x_1261_);
v___x_1263_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(v_node_1255_, v___x_1260_, v___x_1262_, v_x_1222_, v_x_1223_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 0, v___x_1263_);
v___x_1265_ = v___x_1257_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v___x_1263_);
v___x_1265_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
v___y_1238_ = v___x_1265_;
goto v___jp_1237_;
}
}
}
case 2:
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1268_, 0, v_x_1222_);
lean_ctor_set(v___x_1268_, 1, v_x_1223_);
v___y_1238_ = v___x_1268_;
goto v___jp_1237_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1237_:
{
lean_object* v___x_1239_; lean_object* v___x_1241_; 
v___x_1239_ = lean_array_fset(v_xs_x27_1236_, v_j_1227_, v___y_1238_);
lean_dec(v_j_1227_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v___x_1239_);
v___x_1241_ = v___x_1231_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v___x_1239_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
return v___x_1241_;
}
}
}
}
}
else
{
lean_object* v_ks_1271_; lean_object* v_vs_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1290_; 
v_ks_1271_ = lean_ctor_get(v_x_1219_, 0);
v_vs_1272_ = lean_ctor_get(v_x_1219_, 1);
v_isSharedCheck_1290_ = !lean_is_exclusive(v_x_1219_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1274_ = v_x_1219_;
v_isShared_1275_ = v_isSharedCheck_1290_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_vs_1272_);
lean_inc(v_ks_1271_);
lean_dec(v_x_1219_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1290_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1277_; 
if (v_isShared_1275_ == 0)
{
v___x_1277_ = v___x_1274_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_ks_1271_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_vs_1272_);
v___x_1277_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
lean_object* v_newNode_1278_; size_t v___x_1279_; uint8_t v___x_1280_; 
v_newNode_1278_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6___redArg(v___x_1277_, v_x_1222_, v_x_1223_);
v___x_1279_ = ((size_t)7ULL);
v___x_1280_ = lean_usize_dec_le(v___x_1279_, v_x_1221_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; lean_object* v___x_1282_; uint8_t v___x_1283_; 
v___x_1281_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1278_);
v___x_1282_ = lean_unsigned_to_nat(4u);
v___x_1283_ = lean_nat_dec_lt(v___x_1281_, v___x_1282_);
lean_dec(v___x_1281_);
if (v___x_1283_ == 0)
{
lean_object* v_ks_1284_; lean_object* v_vs_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v_ks_1284_ = lean_ctor_get(v_newNode_1278_, 0);
lean_inc_ref(v_ks_1284_);
v_vs_1285_ = lean_ctor_get(v_newNode_1278_, 1);
lean_inc_ref(v_vs_1285_);
lean_dec_ref(v_newNode_1278_);
v___x_1286_ = lean_unsigned_to_nat(0u);
v___x_1287_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_1288_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg(v_x_1221_, v_ks_1284_, v_vs_1285_, v___x_1286_, v___x_1287_);
lean_dec_ref(v_vs_1285_);
lean_dec_ref(v_ks_1284_);
return v___x_1288_;
}
else
{
return v_newNode_1278_;
}
}
else
{
return v_newNode_1278_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg(size_t v_depth_1291_, lean_object* v_keys_1292_, lean_object* v_vals_1293_, lean_object* v_i_1294_, lean_object* v_entries_1295_){
_start:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_array_get_size(v_keys_1292_);
v___x_1297_ = lean_nat_dec_lt(v_i_1294_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_dec(v_i_1294_);
return v_entries_1295_;
}
else
{
lean_object* v_k_1298_; lean_object* v_v_1299_; uint64_t v___x_1300_; size_t v_h_1301_; size_t v___x_1302_; lean_object* v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; size_t v_h_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_k_1298_ = lean_array_fget_borrowed(v_keys_1292_, v_i_1294_);
v_v_1299_ = lean_array_fget_borrowed(v_vals_1293_, v_i_1294_);
v___x_1300_ = l_Lean_instHashableMVarId_hash(v_k_1298_);
v_h_1301_ = lean_uint64_to_usize(v___x_1300_);
v___x_1302_ = ((size_t)5ULL);
v___x_1303_ = lean_unsigned_to_nat(1u);
v___x_1304_ = ((size_t)1ULL);
v___x_1305_ = lean_usize_sub(v_depth_1291_, v___x_1304_);
v___x_1306_ = lean_usize_mul(v___x_1302_, v___x_1305_);
v_h_1307_ = lean_usize_shift_right(v_h_1301_, v___x_1306_);
v___x_1308_ = lean_nat_add(v_i_1294_, v___x_1303_);
lean_dec(v_i_1294_);
lean_inc(v_v_1299_);
lean_inc(v_k_1298_);
v___x_1309_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(v_entries_1295_, v_h_1307_, v_depth_1291_, v_k_1298_, v_v_1299_);
v_i_1294_ = v___x_1308_;
v_entries_1295_ = v___x_1309_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_depth_1311_, lean_object* v_keys_1312_, lean_object* v_vals_1313_, lean_object* v_i_1314_, lean_object* v_entries_1315_){
_start:
{
size_t v_depth_boxed_1316_; lean_object* v_res_1317_; 
v_depth_boxed_1316_ = lean_unbox_usize(v_depth_1311_);
lean_dec(v_depth_1311_);
v_res_1317_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg(v_depth_boxed_1316_, v_keys_1312_, v_vals_1313_, v_i_1314_, v_entries_1315_);
lean_dec_ref(v_vals_1313_);
lean_dec_ref(v_keys_1312_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_x_1318_, lean_object* v_x_1319_, lean_object* v_x_1320_, lean_object* v_x_1321_, lean_object* v_x_1322_){
_start:
{
size_t v_x_6766__boxed_1323_; size_t v_x_6767__boxed_1324_; lean_object* v_res_1325_; 
v_x_6766__boxed_1323_ = lean_unbox_usize(v_x_1319_);
lean_dec(v_x_1319_);
v_x_6767__boxed_1324_ = lean_unbox_usize(v_x_1320_);
lean_dec(v_x_1320_);
v_res_1325_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(v_x_1318_, v_x_6766__boxed_1323_, v_x_6767__boxed_1324_, v_x_1321_, v_x_1322_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2___redArg(lean_object* v_x_1326_, lean_object* v_x_1327_, lean_object* v_x_1328_){
_start:
{
uint64_t v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; lean_object* v___x_1332_; 
v___x_1329_ = l_Lean_instHashableMVarId_hash(v_x_1327_);
v___x_1330_ = lean_uint64_to_usize(v___x_1329_);
v___x_1331_ = ((size_t)1ULL);
v___x_1332_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(v_x_1326_, v___x_1330_, v___x_1331_, v_x_1327_, v_x_1328_);
return v___x_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(lean_object* v_mvarId_1333_, lean_object* v_val_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v___x_1337_; lean_object* v_mctx_1338_; lean_object* v_cache_1339_; lean_object* v_zetaDeltaFVarIds_1340_; lean_object* v_postponed_1341_; lean_object* v_diag_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1371_; 
v___x_1337_ = lean_st_ref_take(v___y_1335_);
v_mctx_1338_ = lean_ctor_get(v___x_1337_, 0);
v_cache_1339_ = lean_ctor_get(v___x_1337_, 1);
v_zetaDeltaFVarIds_1340_ = lean_ctor_get(v___x_1337_, 2);
v_postponed_1341_ = lean_ctor_get(v___x_1337_, 3);
v_diag_1342_ = lean_ctor_get(v___x_1337_, 4);
v_isSharedCheck_1371_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1344_ = v___x_1337_;
v_isShared_1345_ = v_isSharedCheck_1371_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_diag_1342_);
lean_inc(v_postponed_1341_);
lean_inc(v_zetaDeltaFVarIds_1340_);
lean_inc(v_cache_1339_);
lean_inc(v_mctx_1338_);
lean_dec(v___x_1337_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1371_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v_depth_1346_; lean_object* v_levelAssignDepth_1347_; lean_object* v_lmvarCounter_1348_; lean_object* v_mvarCounter_1349_; lean_object* v_lDecls_1350_; lean_object* v_decls_1351_; lean_object* v_userNames_1352_; lean_object* v_lAssignment_1353_; lean_object* v_eAssignment_1354_; lean_object* v_dAssignment_1355_; lean_object* v_instanceTypedMVars_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1370_; 
v_depth_1346_ = lean_ctor_get(v_mctx_1338_, 0);
v_levelAssignDepth_1347_ = lean_ctor_get(v_mctx_1338_, 1);
v_lmvarCounter_1348_ = lean_ctor_get(v_mctx_1338_, 2);
v_mvarCounter_1349_ = lean_ctor_get(v_mctx_1338_, 3);
v_lDecls_1350_ = lean_ctor_get(v_mctx_1338_, 4);
v_decls_1351_ = lean_ctor_get(v_mctx_1338_, 5);
v_userNames_1352_ = lean_ctor_get(v_mctx_1338_, 6);
v_lAssignment_1353_ = lean_ctor_get(v_mctx_1338_, 7);
v_eAssignment_1354_ = lean_ctor_get(v_mctx_1338_, 8);
v_dAssignment_1355_ = lean_ctor_get(v_mctx_1338_, 9);
v_instanceTypedMVars_1356_ = lean_ctor_get(v_mctx_1338_, 10);
v_isSharedCheck_1370_ = !lean_is_exclusive(v_mctx_1338_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1358_ = v_mctx_1338_;
v_isShared_1359_ = v_isSharedCheck_1370_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_instanceTypedMVars_1356_);
lean_inc(v_dAssignment_1355_);
lean_inc(v_eAssignment_1354_);
lean_inc(v_lAssignment_1353_);
lean_inc(v_userNames_1352_);
lean_inc(v_decls_1351_);
lean_inc(v_lDecls_1350_);
lean_inc(v_mvarCounter_1349_);
lean_inc(v_lmvarCounter_1348_);
lean_inc(v_levelAssignDepth_1347_);
lean_inc(v_depth_1346_);
lean_dec(v_mctx_1338_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1370_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1360_ = lean_box(0);
v___x_1361_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2___redArg(v_eAssignment_1354_, v_mvarId_1333_, v_val_1334_);
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 8, v___x_1361_);
v___x_1363_ = v___x_1358_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_depth_1346_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_levelAssignDepth_1347_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_lmvarCounter_1348_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v_mvarCounter_1349_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v_lDecls_1350_);
lean_ctor_set(v_reuseFailAlloc_1369_, 5, v_decls_1351_);
lean_ctor_set(v_reuseFailAlloc_1369_, 6, v_userNames_1352_);
lean_ctor_set(v_reuseFailAlloc_1369_, 7, v_lAssignment_1353_);
lean_ctor_set(v_reuseFailAlloc_1369_, 8, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1369_, 9, v_dAssignment_1355_);
lean_ctor_set(v_reuseFailAlloc_1369_, 10, v_instanceTypedMVars_1356_);
v___x_1363_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___x_1365_; 
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 0, v___x_1363_);
v___x_1365_ = v___x_1344_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1363_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v_cache_1339_);
lean_ctor_set(v_reuseFailAlloc_1368_, 2, v_zetaDeltaFVarIds_1340_);
lean_ctor_set(v_reuseFailAlloc_1368_, 3, v_postponed_1341_);
lean_ctor_set(v_reuseFailAlloc_1368_, 4, v_diag_1342_);
v___x_1365_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1366_; uint8_t v_tag_1367_; 
v___x_1366_ = lean_st_ref_put(v___y_1335_, v___x_1365_);
v_tag_1367_ = 0;
struct lean_results_1 _res = {v___x_1360_, v_tag_1367_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg___boxed(lean_object* v_mvarId_1372_, lean_object* v_val_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_res_1376_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(v_mvarId_1372_, v_val_1373_, v___y_1374_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec(v___y_1374_);
return v_res_1376_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1380_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__2));
v___x_1381_ = lean_unsigned_to_nat(33u);
v___x_1382_ = lean_unsigned_to_nat(105u);
v___x_1383_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__1));
v___x_1384_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15));
v___x_1385_ = l_mkPanicMessageWithDecl(v___x_1384_, v___x_1383_, v___x_1382_, v___x_1381_, v___x_1380_);
return v___x_1385_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1387_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__4));
v___x_1388_ = l_Lean_stringToMessageData(v___x_1387_);
return v___x_1388_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7(void){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1390_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__6));
v___x_1391_ = l_Lean_stringToMessageData(v___x_1390_);
return v___x_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0(lean_object* v___x_1392_, lean_object* v_snd_1393_, lean_object* v_hyp_1394_, lean_object* v___x_1395_, lean_object* v_args_1396_, lean_object* v_fst_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
if (lean_obj_tag(v___x_1392_) == 1)
{
lean_object* v_val_1407_; lean_object* v_focusHyp_1408_; lean_object* v_restHyps_1409_; lean_object* v_proof_1410_; lean_object* v___x_1411_; 
v_val_1407_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_val_1407_);
lean_dec_ref_known(v___x_1392_, 1);
v_focusHyp_1408_ = lean_ctor_get(v_val_1407_, 0);
lean_inc_ref_n(v_focusHyp_1408_, 2);
v_restHyps_1409_ = lean_ctor_get(v_val_1407_, 1);
lean_inc_ref(v_restHyps_1409_);
v_proof_1410_ = lean_ctor_get(v_val_1407_, 2);
lean_inc_ref(v_proof_1410_);
lean_dec(v_val_1407_);
v___x_1411_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_focusHyp_1408_);
if (lean_obj_tag(v___x_1411_) == 1)
{
lean_object* v_val_1412_; lean_object* v_u_1413_; lean_object* v_00_u03c3s_1414_; lean_object* v_hyps_1415_; lean_object* v_target_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1463_; 
v_val_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_val_1412_);
lean_dec_ref_known(v___x_1411_, 1);
v_u_1413_ = lean_ctor_get(v_snd_1393_, 0);
v_00_u03c3s_1414_ = lean_ctor_get(v_snd_1393_, 1);
v_hyps_1415_ = lean_ctor_get(v_snd_1393_, 2);
v_target_1416_ = lean_ctor_get(v_snd_1393_, 3);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_snd_1393_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1418_ = v_snd_1393_;
v_isShared_1419_ = v_isSharedCheck_1463_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_target_1416_);
lean_inc(v_hyps_1415_);
lean_inc(v_00_u03c3s_1414_);
lean_inc(v_u_1413_);
lean_dec(v_snd_1393_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1463_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
uint8_t v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1420_ = 0;
lean_inc_ref(v_00_u03c3s_1414_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v_hyp_1394_, v_00_u03c3s_1414_, v_val_1412_, v___x_1420_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; size_t v_sz_1434_; size_t v___x_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; 
lean_dec(v___y_1421_);
v___x_1423_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_1424_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1425_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v___x_1426_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1427_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__0));
v___x_1428_ = l_Lean_Name_mkStr6(v___x_1423_, v___x_1424_, v___x_1425_, v___x_1395_, v___x_1426_, v___x_1427_);
v___x_1429_ = lean_box(0);
lean_inc_n(v_u_1413_, 2);
v___x_1430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1430_, 0, v_u_1413_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
lean_inc_ref(v___x_1430_);
v___x_1431_ = l_Lean_mkConst(v___x_1428_, v___x_1430_);
lean_inc_ref_n(v_target_1416_, 2);
lean_inc_ref(v_focusHyp_1408_);
lean_inc_ref_n(v_restHyps_1409_, 2);
lean_inc_ref_n(v_00_u03c3s_1414_, 2);
v___x_1432_ = lean_alloc_closure((void*)(l_Lean_mkApp7), 8, 7);
lean_closure_set(v___x_1432_, 0, v___x_1431_);
lean_closure_set(v___x_1432_, 1, v_00_u03c3s_1414_);
lean_closure_set(v___x_1432_, 2, v_hyps_1415_);
lean_closure_set(v___x_1432_, 3, v_restHyps_1409_);
lean_closure_set(v___x_1432_, 4, v_focusHyp_1408_);
lean_closure_set(v___x_1432_, 5, v_target_1416_);
lean_closure_set(v___x_1432_, 6, v_proof_1410_);
v___x_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1433_, 0, v_focusHyp_1408_);
lean_ctor_set(v___x_1433_, 1, v___x_1432_);
v_sz_1434_ = lean_array_size(v_args_1396_);
v___x_1435_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1(v___x_1430_, v_u_1413_, v_00_u03c3s_1414_, v_restHyps_1409_, v_target_1416_, v_args_1396_, v_sz_1434_, v___x_1435_, v___x_1433_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
lean_object* v_fst_1438_; lean_object* v_snd_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1461_; 
v_fst_1438_ = lean_ctor_get(v___y_1436_, 0);
v_snd_1439_ = lean_ctor_get(v___y_1436_, 1);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___y_1436_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1441_ = v___y_1436_;
v_isShared_1442_ = v_isSharedCheck_1461_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_snd_1439_);
lean_inc(v_fst_1438_);
lean_dec(v___y_1436_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1461_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1443_; lean_object* v___x_1445_; 
lean_inc_ref(v_00_u03c3s_1414_);
lean_inc(v_u_1413_);
v___x_1443_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_u_1413_, v_00_u03c3s_1414_, v_restHyps_1409_, v_fst_1438_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 2, v___x_1443_);
v___x_1445_ = v___x_1418_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_u_1413_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_00_u03c3s_1414_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v_target_1416_);
v___x_1445_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
v___x_1446_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_1445_);
v___x_1447_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_1446_, v___x_1447_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
if (v___y_1449_ == 0)
{
lean_object* v___x_1450_; lean_object* v___y_1451_; uint8_t v___y_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
lean_inc(v___y_1448_);
v___x_1450_ = lean_apply_1(v_snd_1439_, v___y_1448_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(v_fst_1397_, v___x_1450_, v___y_1403_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
lean_dec(v___y_1451_);
v___x_1453_ = l_Lean_Expr_mvarId_x21(v___y_1448_);
lean_dec(v___y_1448_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set_tag(v___x_1441_, 1);
lean_ctor_set(v___x_1441_, 1, v___x_1429_);
lean_ctor_set(v___x_1441_, 0, v___x_1453_);
v___x_1455_ = v___x_1441_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1458_, 1, v___x_1429_);
v___x_1455_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1455_, v___y_1399_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
}
}
else
{
uint8_t v_tag_1459_; 
lean_del_object(v___x_1441_);
lean_dec(v_snd_1439_);
lean_dec(v_fst_1397_);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1448_, v_tag_1459_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1462_; 
lean_del_object(v___x_1418_);
lean_dec_ref(v_target_1416_);
lean_dec_ref(v_00_u03c3s_1414_);
lean_dec(v_u_1413_);
lean_dec_ref(v_restHyps_1409_);
lean_dec(v_fst_1397_);
v_tag_1462_ = 1;
struct lean_results_1 _res = {v___y_1436_, v_tag_1462_};
return _res;
}
}
else
{
lean_del_object(v___x_1418_);
lean_dec_ref(v_target_1416_);
lean_dec_ref(v_hyps_1415_);
lean_dec_ref(v_00_u03c3s_1414_);
lean_dec(v_u_1413_);
lean_dec_ref(v_proof_1410_);
lean_dec_ref(v_restHyps_1409_);
lean_dec_ref(v_focusHyp_1408_);
lean_dec(v_fst_1397_);
lean_dec_ref(v___x_1395_);
struct lean_results_1 _res = {v___y_1421_, v___y_1422_};
return _res;
}
}
}
else
{
lean_object* v___x_1464_; 
lean_dec(v___x_1411_);
lean_dec_ref(v_proof_1410_);
lean_dec_ref(v_restHyps_1409_);
lean_dec_ref(v_focusHyp_1408_);
lean_dec(v_fst_1397_);
lean_dec_ref(v___x_1395_);
lean_dec(v_hyp_1394_);
lean_dec_ref(v_snd_1393_);
v___x_1464_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__3);
return l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3(v___x_1464_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
}
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_dec(v_fst_1397_);
lean_dec_ref(v___x_1395_);
lean_dec_ref(v_snd_1393_);
lean_dec(v___x_1392_);
v___x_1467_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5, &l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__5);
v___x_1468_ = l_Lean_MessageData_ofSyntax(v_hyp_1394_);
v___x_1469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1467_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7, &l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___closed__7);
v___x_1471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v___x_1471_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___boxed(lean_object* v___x_1474_, lean_object* v_snd_1475_, lean_object* v_hyp_1476_, lean_object* v___x_1477_, lean_object* v_args_1478_, lean_object* v_fst_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v_res_1489_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0(v___x_1474_, v_snd_1475_, v_hyp_1476_, v___x_1477_, v_args_1478_, v_fst_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
v_res_1489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1489_, 0, _res.v0);
}
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec_ref(v_args_1478_);
return v_res_1489_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize(lean_object* v_x_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_){
_start:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; uint8_t v___x_1509_; 
v___x_1507_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1508_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2));
lean_inc(v_x_1497_);
v___x_1509_ = l_Lean_Syntax_isOfKind(v_x_1497_, v___x_1508_);
if (v___x_1509_ == 0)
{
lean_dec(v_x_1497_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
}
else
{
lean_object* v___x_1512_; lean_object* v_hyp_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v_args_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v___x_1512_ = lean_unsigned_to_nat(1u);
v_hyp_1513_ = l_Lean_Syntax_getArg(v_x_1497_, v___x_1512_);
v___x_1514_ = lean_unsigned_to_nat(2u);
v___x_1515_ = l_Lean_Syntax_getArg(v_x_1497_, v___x_1514_);
lean_dec(v_x_1497_);
v_args_1516_ = l_Lean_Syntax_getArgs(v___x_1515_);
lean_dec(v___x_1515_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(v_a_1499_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
lean_object* v_fst_1519_; lean_object* v_snd_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___y_1523_; 
v_fst_1519_ = lean_ctor_get(v___y_1517_, 0);
lean_inc_n(v_fst_1519_, 2);
v_snd_1520_ = lean_ctor_get(v___y_1517_, 1);
lean_inc_n(v_snd_1520_, 2);
lean_dec(v___y_1517_);
v___x_1521_ = l_Lean_TSyntax_getId(v_hyp_1513_);
v___x_1522_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHyp(v_snd_1520_, v___x_1521_);
lean_dec(v___x_1521_);
v___y_1523_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___lam__0___boxed), 15, 6);
lean_closure_set(v___y_1523_, 0, v___x_1522_);
lean_closure_set(v___y_1523_, 1, v_snd_1520_);
lean_closure_set(v___y_1523_, 2, v_hyp_1513_);
lean_closure_set(v___y_1523_, 3, v___x_1507_);
lean_closure_set(v___y_1523_, 4, v_args_1516_);
lean_closure_set(v___y_1523_, 5, v_fst_1519_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(v_fst_1519_, v___y_1523_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_);
}
else
{
uint8_t v_tag_1526_; 
lean_dec_ref(v_args_1516_);
lean_dec(v_hyp_1513_);
v_tag_1526_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1526_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___boxed(lean_object* v_x_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_){
_start:
{
lean_object* v_res_1537_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize(v_x_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_);
v_res_1537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1537_, 0, _res.v0);
}
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_a_1533_);
lean_dec_ref(v_a_1532_);
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
return v_res_1537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2(lean_object* v_mvarId_1538_, lean_object* v_val_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(v_mvarId_1538_, v_val_1539_, v___y_1545_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___boxed(lean_object* v_mvarId_1551_, lean_object* v_val_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v_res_1562_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2(v_mvarId_1551_, v_val_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
v_res_1562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1562_, 0, _res.v0);
}
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
return v_res_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2(lean_object* v_00_u03b2_1563_, lean_object* v_x_1564_, lean_object* v_x_1565_, lean_object* v_x_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2___redArg(v_x_1564_, v_x_1565_, v_x_1566_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_1568_, lean_object* v_x_1569_, size_t v_x_1570_, size_t v_x_1571_, lean_object* v_x_1572_, lean_object* v_x_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___redArg(v_x_1569_, v_x_1570_, v_x_1571_, v_x_1572_, v_x_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1575_, lean_object* v_x_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_, lean_object* v_x_1579_, lean_object* v_x_1580_){
_start:
{
size_t v_x_7311__boxed_1581_; size_t v_x_7312__boxed_1582_; lean_object* v_res_1583_; 
v_x_7311__boxed_1581_ = lean_unbox_usize(v_x_1577_);
lean_dec(v_x_1577_);
v_x_7312__boxed_1582_ = lean_unbox_usize(v_x_1578_);
lean_dec(v_x_1578_);
v_res_1583_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5(v_00_u03b2_1575_, v_x_1576_, v_x_7311__boxed_1581_, v_x_7312__boxed_1582_, v_x_1579_, v_x_1580_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_1584_, lean_object* v_n_1585_, lean_object* v_k_1586_, lean_object* v_v_1587_){
_start:
{
lean_object* v___x_1588_; 
v___x_1588_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6___redArg(v_n_1585_, v_k_1586_, v_v_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7(lean_object* v_00_u03b2_1589_, size_t v_depth_1590_, lean_object* v_keys_1591_, lean_object* v_vals_1592_, lean_object* v_heq_1593_, lean_object* v_i_1594_, lean_object* v_entries_1595_){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___redArg(v_depth_1590_, v_keys_1591_, v_vals_1592_, v_i_1594_, v_entries_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b2_1597_, lean_object* v_depth_1598_, lean_object* v_keys_1599_, lean_object* v_vals_1600_, lean_object* v_heq_1601_, lean_object* v_i_1602_, lean_object* v_entries_1603_){
_start:
{
size_t v_depth_boxed_1604_; lean_object* v_res_1605_; 
v_depth_boxed_1604_ = lean_unbox_usize(v_depth_1598_);
lean_dec(v_depth_1598_);
v_res_1605_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__7(v_00_u03b2_1597_, v_depth_boxed_1604_, v_keys_1599_, v_vals_1600_, v_heq_1601_, v_i_1602_, v_entries_1603_);
lean_dec_ref(v_vals_1600_);
lean_dec_ref(v_keys_1599_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_1606_, lean_object* v_x_1607_, lean_object* v_x_1608_, lean_object* v_x_1609_, lean_object* v_x_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2_spec__2_spec__5_spec__6_spec__7___redArg(v_x_1607_, v_x_1608_, v_x_1609_, v_x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1(){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1621_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1622_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___closed__2));
v___x_1623_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___closed__1));
v___x_1624_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1621_, v___x_1622_, v___x_1623_, v___x_1624_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___boxed(lean_object* v_a_1627_){
_start:
{
lean_object* v_res_1628_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1();
v_res_1628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1628_, 0, _res.v0);
}
return v_res_1628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg(lean_object* v___y_1629_){
_start:
{
lean_object* v___x_1631_; lean_object* v_ngen_1632_; lean_object* v_namePrefix_1633_; lean_object* v_idx_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1664_; 
v___x_1631_ = lean_st_ref_get(v___y_1629_);
v_ngen_1632_ = lean_ctor_get(v___x_1631_, 2);
lean_inc_ref(v_ngen_1632_);
lean_dec(v___x_1631_);
v_namePrefix_1633_ = lean_ctor_get(v_ngen_1632_, 0);
v_idx_1634_ = lean_ctor_get(v_ngen_1632_, 1);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_ngen_1632_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1636_ = v_ngen_1632_;
v_isShared_1637_ = v_isSharedCheck_1664_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_idx_1634_);
lean_inc(v_namePrefix_1633_);
lean_dec(v_ngen_1632_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1664_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v_r_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1642_; 
lean_inc(v_idx_1634_);
lean_inc(v_namePrefix_1633_);
v_r_1638_ = l_Lean_Name_num___override(v_namePrefix_1633_, v_idx_1634_);
v___x_1639_ = lean_unsigned_to_nat(1u);
v___x_1640_ = lean_nat_add(v_idx_1634_, v___x_1639_);
lean_dec(v_idx_1634_);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 1, v___x_1640_);
v___x_1642_ = v___x_1636_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_namePrefix_1633_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v___x_1640_);
v___x_1642_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1643_; lean_object* v_env_1644_; lean_object* v_nextMacroScope_1645_; lean_object* v_auxDeclNGen_1646_; lean_object* v_traceState_1647_; lean_object* v_cache_1648_; lean_object* v_recordedDeps_1649_; lean_object* v_messages_1650_; lean_object* v_infoState_1651_; lean_object* v_snapshotTasks_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1661_; 
v___x_1643_ = lean_st_ref_take(v___y_1629_);
v_env_1644_ = lean_ctor_get(v___x_1643_, 0);
v_nextMacroScope_1645_ = lean_ctor_get(v___x_1643_, 1);
v_auxDeclNGen_1646_ = lean_ctor_get(v___x_1643_, 3);
v_traceState_1647_ = lean_ctor_get(v___x_1643_, 4);
v_cache_1648_ = lean_ctor_get(v___x_1643_, 5);
v_recordedDeps_1649_ = lean_ctor_get(v___x_1643_, 6);
v_messages_1650_ = lean_ctor_get(v___x_1643_, 7);
v_infoState_1651_ = lean_ctor_get(v___x_1643_, 8);
v_snapshotTasks_1652_ = lean_ctor_get(v___x_1643_, 9);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1643_);
if (v_isSharedCheck_1661_ == 0)
{
lean_object* v_unused_1662_; 
v_unused_1662_ = lean_ctor_get(v___x_1643_, 2);
lean_dec(v_unused_1662_);
v___x_1654_ = v___x_1643_;
v_isShared_1655_ = v_isSharedCheck_1661_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_snapshotTasks_1652_);
lean_inc(v_infoState_1651_);
lean_inc(v_messages_1650_);
lean_inc(v_recordedDeps_1649_);
lean_inc(v_cache_1648_);
lean_inc(v_traceState_1647_);
lean_inc(v_auxDeclNGen_1646_);
lean_inc(v_nextMacroScope_1645_);
lean_inc(v_env_1644_);
lean_dec(v___x_1643_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1661_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1657_; 
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 2, v___x_1642_);
v___x_1657_ = v___x_1654_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_env_1644_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v_nextMacroScope_1645_);
lean_ctor_set(v_reuseFailAlloc_1660_, 2, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1660_, 3, v_auxDeclNGen_1646_);
lean_ctor_set(v_reuseFailAlloc_1660_, 4, v_traceState_1647_);
lean_ctor_set(v_reuseFailAlloc_1660_, 5, v_cache_1648_);
lean_ctor_set(v_reuseFailAlloc_1660_, 6, v_recordedDeps_1649_);
lean_ctor_set(v_reuseFailAlloc_1660_, 7, v_messages_1650_);
lean_ctor_set(v_reuseFailAlloc_1660_, 8, v_infoState_1651_);
lean_ctor_set(v_reuseFailAlloc_1660_, 9, v_snapshotTasks_1652_);
v___x_1657_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1658_; uint8_t v_tag_1659_; 
v___x_1658_ = lean_st_ref_put(v___y_1629_, v___x_1657_);
v_tag_1659_ = 0;
struct lean_results_1 _res = {v_r_1638_, v_tag_1659_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg___boxed(lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v_res_1667_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg(v___y_1665_);
v_res_1667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1667_, 0, _res.v0);
}
lean_dec(v___y_1665_);
return v_res_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0(lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg(v___y_1675_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___boxed(lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
lean_object* v_res_1688_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0(v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
v_res_1688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1688_, 0, _res.v0);
}
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
return v_res_1688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg(lean_object* v_e_1689_, lean_object* v___y_1690_){
_start:
{
uint8_t v___x_1692_; 
v___x_1692_ = l_Lean_Expr_hasMVar(v_e_1689_);
if (v___x_1692_ == 0)
{
uint8_t v_tag_1693_; 
v_tag_1693_ = 0;
struct lean_results_1 _res = {v_e_1689_, v_tag_1693_};
return _res;
}
else
{
lean_object* v___x_1694_; lean_object* v_mctx_1695_; lean_object* v___x_1696_; lean_object* v_fst_1697_; lean_object* v_snd_1698_; lean_object* v___x_1699_; lean_object* v_cache_1700_; lean_object* v_zetaDeltaFVarIds_1701_; lean_object* v_postponed_1702_; lean_object* v_diag_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1712_; 
v___x_1694_ = lean_st_ref_get(v___y_1690_);
v_mctx_1695_ = lean_ctor_get(v___x_1694_, 0);
lean_inc_ref(v_mctx_1695_);
lean_dec(v___x_1694_);
v___x_1696_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1689_, v_mctx_1695_);
v_fst_1697_ = lean_ctor_get(v___x_1696_, 0);
lean_inc(v_fst_1697_);
v_snd_1698_ = lean_ctor_get(v___x_1696_, 1);
lean_inc(v_snd_1698_);
lean_dec_ref(v___x_1696_);
v___x_1699_ = lean_st_ref_take(v___y_1690_);
v_cache_1700_ = lean_ctor_get(v___x_1699_, 1);
v_zetaDeltaFVarIds_1701_ = lean_ctor_get(v___x_1699_, 2);
v_postponed_1702_ = lean_ctor_get(v___x_1699_, 3);
v_diag_1703_ = lean_ctor_get(v___x_1699_, 4);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1699_);
if (v_isSharedCheck_1712_ == 0)
{
lean_object* v_unused_1713_; 
v_unused_1713_ = lean_ctor_get(v___x_1699_, 0);
lean_dec(v_unused_1713_);
v___x_1705_ = v___x_1699_;
v_isShared_1706_ = v_isSharedCheck_1712_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_diag_1703_);
lean_inc(v_postponed_1702_);
lean_inc(v_zetaDeltaFVarIds_1701_);
lean_inc(v_cache_1700_);
lean_dec(v___x_1699_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1712_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1708_; 
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 0, v_snd_1698_);
v___x_1708_ = v___x_1705_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_snd_1698_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v_cache_1700_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v_zetaDeltaFVarIds_1701_);
lean_ctor_set(v_reuseFailAlloc_1711_, 3, v_postponed_1702_);
lean_ctor_set(v_reuseFailAlloc_1711_, 4, v_diag_1703_);
v___x_1708_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1709_; uint8_t v_tag_1710_; 
v___x_1709_ = lean_st_ref_put(v___y_1690_, v___x_1708_);
v_tag_1710_ = 0;
struct lean_results_1 _res = {v_fst_1697_, v_tag_1710_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg___boxed(lean_object* v_e_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v_res_1717_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg(v_e_1714_, v___y_1715_);
v_res_1717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1717_, 0, _res.v0);
}
lean_dec(v___y_1715_);
return v_res_1717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1(lean_object* v_e_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg(v_e_1718_, v___y_1724_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___boxed(lean_object* v_e_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
lean_object* v_res_1740_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1(v_e_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_);
v_res_1740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1740_, 0, _res.v0);
}
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
return v_res_1740_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2(lean_object* v___x_1741_, lean_object* v___x_1742_, lean_object* v___x_1743_, lean_object* v___x_1744_, lean_object* v___x_1745_, lean_object* v_as_1746_, size_t v_sz_1747_, size_t v_i_1748_, lean_object* v_b_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v_a_1760_; uint8_t v___x_1765_; 
v___x_1765_ = lean_usize_dec_lt(v_i_1748_, v_sz_1747_);
if (v___x_1765_ == 0)
{
uint8_t v_tag_1766_; 
lean_dec_ref(v___x_1745_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1743_);
lean_dec(v___x_1742_);
lean_dec(v___x_1741_);
v_tag_1766_ = 0;
struct lean_results_1 _res = {v_b_1749_, v_tag_1766_};
return _res;
}
else
{
lean_object* v_fst_1767_; lean_object* v_snd_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1813_; 
v_fst_1767_ = lean_ctor_get(v_b_1749_, 0);
v_snd_1768_ = lean_ctor_get(v_b_1749_, 1);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_b_1749_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1770_ = v_b_1749_;
v_isShared_1771_ = v_isSharedCheck_1813_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_snd_1768_);
lean_inc(v_fst_1767_);
lean_dec(v_b_1749_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1813_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v_val_1776_; lean_object* v_a_1787_; lean_object* v___y_1788_; uint8_t v___y_1789_; 
v___x_1772_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_1773_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1774_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v_a_1787_ = lean_array_uget_borrowed(v_as_1746_, v_i_1748_);
lean_inc(v_a_1787_);
lean_inc(v_fst_1767_);
lean_inc_ref(v___x_1744_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful(v___x_1744_, v_fst_1767_, v_a_1787_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
if (v___y_1789_ == 0)
{
if (!lean_is_scalar(v___y_1788_))
{
lean_object* v_val_1811_; 
lean_del_object(v___x_1770_);
v_val_1811_ = lean_ctor_get(v___y_1788_, 0);
lean_inc(v_val_1811_);
lean_dec_ref_known(v___y_1788_, 1);
v_val_1776_ = v_val_1811_;
goto v___jp_1775_;
}
else
{
lean_object* v___y_1790_; uint8_t v___y_1791_; 
lean_inc(v_a_1787_);
lean_inc(v_fst_1767_);
lean_inc_ref(v___x_1744_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure(v___x_1744_, v_fst_1767_, v_a_1787_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
if (!lean_is_scalar(v___y_1790_))
{
lean_object* v_val_1809_; 
lean_del_object(v___x_1770_);
v_val_1809_ = lean_ctor_get(v___y_1790_, 0);
lean_inc(v_val_1809_);
lean_dec_ref_known(v___y_1790_, 1);
v_val_1776_ = v_val_1809_;
goto v___jp_1775_;
}
else
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
lean_inc(v_a_1787_);
lean_inc(v_fst_1767_);
lean_inc_ref(v___x_1744_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeForall(v___x_1744_, v_fst_1767_, v_a_1787_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
if (!lean_is_scalar(v___y_1792_))
{
lean_object* v_val_1807_; 
lean_del_object(v___x_1770_);
v_val_1807_ = lean_ctor_get(v___y_1792_, 0);
lean_inc(v_val_1807_);
lean_dec_ref_known(v___y_1792_, 1);
v_val_1776_ = v_val_1807_;
goto v___jp_1775_;
}
else
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
v___x_1794_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___closed__1);
lean_inc(v_fst_1767_);
v___x_1795_ = l_Lean_MessageData_ofExpr(v_fst_1767_);
v___x_1796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1794_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v___x_1797_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__8);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
lean_inc(v_a_1787_);
v___x_1799_ = l_Lean_MessageData_ofSyntax(v_a_1787_);
v___x_1800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1798_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful_spec__0___redArg(v___x_1800_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
if (v___y_1802_ == 0)
{
lean_object* v___x_1804_; 
lean_dec(v___y_1801_);
if (v_isShared_1771_ == 0)
{
v___x_1804_ = v___x_1770_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_fst_1767_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v_snd_1768_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
v_a_1760_ = v___x_1804_;
goto v___jp_1759_;
}
}
else
{
uint8_t v_tag_1806_; 
lean_del_object(v___x_1770_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec_ref(v___x_1745_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1743_);
lean_dec(v___x_1742_);
lean_dec(v___x_1741_);
v_tag_1806_ = 1;
struct lean_results_1 _res = {v___y_1801_, v_tag_1806_};
return _res;
}
}
}
else
{
uint8_t v_tag_1808_; 
lean_del_object(v___x_1770_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec_ref(v___x_1745_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1743_);
lean_dec(v___x_1742_);
lean_dec(v___x_1741_);
v_tag_1808_ = 1;
struct lean_results_1 _res = {v___y_1792_, v_tag_1808_};
return _res;
}
}
}
else
{
uint8_t v_tag_1810_; 
lean_del_object(v___x_1770_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec_ref(v___x_1745_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1743_);
lean_dec(v___x_1742_);
lean_dec(v___x_1741_);
v_tag_1810_ = 1;
struct lean_results_1 _res = {v___y_1790_, v_tag_1810_};
return _res;
}
}
}
else
{
uint8_t v_tag_1812_; 
lean_del_object(v___x_1770_);
lean_dec(v_snd_1768_);
lean_dec(v_fst_1767_);
lean_dec_ref(v___x_1745_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1743_);
lean_dec(v___x_1742_);
lean_dec(v___x_1741_);
v_tag_1812_ = 1;
struct lean_results_1 _res = {v___y_1788_, v_tag_1812_};
return _res;
}
v___jp_1775_:
{
lean_object* v_fst_1777_; lean_object* v_snd_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1786_; 
v_fst_1777_ = lean_ctor_get(v_val_1776_, 0);
v_snd_1778_ = lean_ctor_get(v_val_1776_, 1);
v_isSharedCheck_1786_ = !lean_is_exclusive(v_val_1776_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1780_ = v_val_1776_;
v_isShared_1781_ = v_isSharedCheck_1786_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_snd_1778_);
lean_inc(v_fst_1777_);
lean_dec(v_val_1776_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1786_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___f_1782_; lean_object* v___x_1784_; 
lean_inc_ref(v___x_1745_);
lean_inc(v_fst_1777_);
lean_inc_ref(v___x_1744_);
lean_inc_ref(v___x_1743_);
lean_inc(v___x_1742_);
lean_inc(v___x_1741_);
v___f_1782_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__1___lam__0), 13, 12);
lean_closure_set(v___f_1782_, 0, v___x_1772_);
lean_closure_set(v___f_1782_, 1, v___x_1773_);
lean_closure_set(v___f_1782_, 2, v___x_1774_);
lean_closure_set(v___f_1782_, 3, v___x_1741_);
lean_closure_set(v___f_1782_, 4, v___x_1742_);
lean_closure_set(v___f_1782_, 5, v___x_1743_);
lean_closure_set(v___f_1782_, 6, v___x_1744_);
lean_closure_set(v___f_1782_, 7, v_fst_1767_);
lean_closure_set(v___f_1782_, 8, v_fst_1777_);
lean_closure_set(v___f_1782_, 9, v___x_1745_);
lean_closure_set(v___f_1782_, 10, v_snd_1778_);
lean_closure_set(v___f_1782_, 11, v_snd_1768_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 1, v___f_1782_);
v___x_1784_ = v___x_1780_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_fst_1777_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v___f_1782_);
v___x_1784_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
v_a_1760_ = v___x_1784_;
goto v___jp_1759_;
}
}
}
}
}
v___jp_1759_:
{
size_t v___x_1761_; size_t v___x_1762_; 
v___x_1761_ = ((size_t)1ULL);
v___x_1762_ = lean_usize_add(v_i_1748_, v___x_1761_);
v_i_1748_ = v___x_1762_;
v_b_1749_ = v_a_1760_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2___boxed(lean_object** _args){
lean_object* v___x_1814_ = _args[0];
lean_object* v___x_1815_ = _args[1];
lean_object* v___x_1816_ = _args[2];
lean_object* v___x_1817_ = _args[3];
lean_object* v___x_1818_ = _args[4];
lean_object* v_as_1819_ = _args[5];
lean_object* v_sz_1820_ = _args[6];
lean_object* v_i_1821_ = _args[7];
lean_object* v_b_1822_ = _args[8];
lean_object* v___y_1823_ = _args[9];
lean_object* v___y_1824_ = _args[10];
lean_object* v___y_1825_ = _args[11];
lean_object* v___y_1826_ = _args[12];
lean_object* v___y_1827_ = _args[13];
lean_object* v___y_1828_ = _args[14];
lean_object* v___y_1829_ = _args[15];
lean_object* v___y_1830_ = _args[16];
lean_object* v___y_1831_ = _args[17];
_start:
{
size_t v_sz_boxed_1832_; size_t v_i_boxed_1833_; lean_object* v_res_1834_; 
v_sz_boxed_1832_ = lean_unbox_usize(v_sz_1820_);
lean_dec(v_sz_1820_);
v_i_boxed_1833_ = lean_unbox_usize(v_i_1821_);
lean_dec(v_i_1821_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2(v___x_1814_, v___x_1815_, v___x_1816_, v___x_1817_, v___x_1818_, v_as_1819_, v_sz_boxed_1832_, v_i_boxed_1833_, v_b_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
v_res_1834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1834_, 0, _res.v0);
}
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
lean_dec(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
lean_dec_ref(v_as_1819_);
return v_res_1834_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1842_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__3));
v___x_1843_ = lean_unsigned_to_nat(33u);
v___x_1844_ = lean_unsigned_to_nat(175u);
v___x_1845_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__2));
v___x_1846_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__15));
v___x_1847_ = l_mkPanicMessageWithDecl(v___x_1846_, v___x_1845_, v___x_1844_, v___x_1843_, v___x_1842_);
return v___x_1847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0(lean_object* v___x_1848_, lean_object* v___x_1849_, uint8_t v___x_1850_, lean_object* v_u_1851_, lean_object* v_00_u03c3s_1852_, lean_object* v___x_1853_, lean_object* v_hyp_1854_, lean_object* v_hyps_1855_, lean_object* v_target_1856_, lean_object* v_args_1857_, lean_object* v_fst_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v___y_1868_; uint8_t v___y_1869_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTerm(v___x_1848_, v___x_1849_, v___x_1850_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1868_ = _res.v0;
v___y_1869_ = _res.v1;
}
if (v___y_1869_ == 0)
{
lean_object* v___x_1870_; 
lean_inc(v___y_1868_);
v___x_1870_ = lean_infer_type(v___y_1868_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
if (lean_ptr_tag(v___x_1870_) == 0)
{
lean_object* v_a_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1945_; 
v_a_1871_ = lean_ctor_get(v___x_1870_, 0);
v_isSharedCheck_1945_ = !lean_is_exclusive(v___x_1870_);
if (v_isSharedCheck_1945_ == 0)
{
v___x_1873_ = v___x_1870_;
v_isShared_1874_ = v_isSharedCheck_1945_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_a_1871_);
lean_dec(v___x_1870_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1945_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1884_; 
v___x_1875_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__0));
v___x_1876_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__2_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1877_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpStateful___closed__1));
v___x_1878_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__0));
v___x_1879_ = lean_box(0);
lean_inc(v_u_1851_);
v___x_1880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1880_, 0, v_u_1851_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
lean_inc_ref(v___x_1880_);
v___x_1881_ = l_Lean_mkConst(v___x_1878_, v___x_1880_);
lean_inc_ref(v_00_u03c3s_1852_);
v___x_1882_ = l_Lean_Expr_app___override(v___x_1881_, v_00_u03c3s_1852_);
if (v_isShared_1874_ == 0)
{
lean_ctor_set_tag(v___x_1873_, 1);
lean_ctor_set(v___x_1873_, 0, v___x_1882_);
v___x_1884_ = v___x_1873_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1882_);
v___x_1884_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
uint8_t v___x_1885_; lean_object* v___x_1886_; lean_object* v___y_1887_; uint8_t v___y_1888_; 
v___x_1885_ = 0;
v___x_1886_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1884_, v___x_1885_, v___x_1886_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1887_ = _res.v0;
v___y_1888_ = _res.v1;
}
if (v___y_1888_ == 0)
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; 
v___x_1889_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mSpecializeImpPure___closed__5));
lean_inc_ref(v___x_1853_);
v___x_1890_ = l_Lean_Name_mkStr5(v___x_1875_, v___x_1876_, v___x_1877_, v___x_1853_, v___x_1889_);
lean_inc_ref(v___x_1880_);
v___x_1891_ = l_Lean_mkConst(v___x_1890_, v___x_1880_);
lean_inc(v___y_1887_);
lean_inc_ref(v_00_u03c3s_1852_);
lean_inc(v_a_1871_);
v___x_1892_ = l_Lean_mkApp3(v___x_1891_, v_a_1871_, v_00_u03c3s_1852_, v___y_1887_);
v___x_1893_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_1892_, v___x_1893_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
lean_object* v___y_1896_; uint8_t v___y_1897_; lean_object* v___y_1898_; uint8_t v___y_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; size_t v_sz_1909_; size_t v___x_1910_; lean_object* v___y_1911_; uint8_t v___y_1912_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__0___redArg(v___y_1866_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__1___redArg(v___y_1887_, v___y_1864_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
v___x_1900_ = l_Lean_TSyntax_getId(v_hyp_1854_);
v___x_1901_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
lean_ctor_set(v___x_1901_, 1, v___y_1896_);
lean_ctor_set(v___x_1901_, 2, v___y_1898_);
v___x_1902_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_1901_);
v___x_1903_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__15_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1904_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__1));
v___x_1905_ = l_Lean_Name_mkStr6(v___x_1875_, v___x_1876_, v___x_1877_, v___x_1853_, v___x_1903_, v___x_1904_);
lean_inc_ref(v___x_1880_);
v___x_1906_ = l_Lean_mkConst(v___x_1905_, v___x_1880_);
lean_inc_ref_n(v_target_1856_, 2);
lean_inc_ref_n(v_hyps_1855_, 2);
lean_inc_ref(v___x_1902_);
lean_inc_ref_n(v_00_u03c3s_1852_, 2);
v___x_1907_ = lean_alloc_closure((void*)(l_Lean_mkApp8), 9, 8);
lean_closure_set(v___x_1907_, 0, v___x_1906_);
lean_closure_set(v___x_1907_, 1, v_00_u03c3s_1852_);
lean_closure_set(v___x_1907_, 2, v_a_1871_);
lean_closure_set(v___x_1907_, 3, v___x_1902_);
lean_closure_set(v___x_1907_, 4, v_hyps_1855_);
lean_closure_set(v___x_1907_, 5, v_target_1856_);
lean_closure_set(v___x_1907_, 6, v___y_1894_);
lean_closure_set(v___x_1907_, 7, v___y_1868_);
v___x_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1902_);
lean_ctor_set(v___x_1908_, 1, v___x_1907_);
v_sz_1909_ = lean_array_size(v_args_1857_);
v___x_1910_ = ((size_t)0ULL);
lean_inc(v_u_1851_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure_spec__2(v___x_1880_, v_u_1851_, v_00_u03c3s_1852_, v_hyps_1855_, v_target_1856_, v_args_1857_, v_sz_1909_, v___x_1910_, v___x_1908_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1911_ = _res.v0;
v___y_1912_ = _res.v1;
}
if (v___y_1912_ == 0)
{
lean_object* v_fst_1913_; lean_object* v_snd_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1940_; 
v_fst_1913_ = lean_ctor_get(v___y_1911_, 0);
v_snd_1914_ = lean_ctor_get(v___y_1911_, 1);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___y_1911_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1916_ = v___y_1911_;
v_isShared_1917_ = v_isSharedCheck_1940_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_snd_1914_);
lean_inc(v_fst_1913_);
lean_dec(v___y_1911_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1940_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1918_; 
lean_inc(v_fst_1913_);
v___x_1918_ = l_Lean_Elab_Tactic_Do_ProofMode_parseHyp_x3f(v_fst_1913_);
if (lean_obj_tag(v___x_1918_) == 1)
{
lean_object* v_val_1919_; lean_object* v___y_1920_; uint8_t v___y_1921_; 
v_val_1919_ = lean_ctor_get(v___x_1918_, 0);
lean_inc(v_val_1919_);
lean_dec_ref_known(v___x_1918_, 1);
lean_inc_ref(v_00_u03c3s_1852_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v_hyp_1854_, v_00_u03c3s_1852_, v_val_1919_, v___x_1850_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1920_ = _res.v0;
v___y_1921_ = _res.v1;
}
if (v___y_1921_ == 0)
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___y_1925_; uint8_t v___y_1926_; 
lean_dec(v___y_1920_);
lean_inc_ref(v_00_u03c3s_1852_);
lean_inc(v_u_1851_);
v___x_1922_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_u_1851_, v_00_u03c3s_1852_, v_hyps_1855_, v_fst_1913_);
v___x_1923_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1923_, 0, v_u_1851_);
lean_ctor_set(v___x_1923_, 1, v_00_u03c3s_1852_);
lean_ctor_set(v___x_1923_, 2, v___x_1922_);
lean_ctor_set(v___x_1923_, 3, v_target_1856_);
v___x_1924_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_1923_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_1924_, v___x_1886_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
if (v___y_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___y_1928_; uint8_t v___y_1929_; lean_object* v___x_1930_; lean_object* v___x_1932_; 
lean_inc(v___y_1925_);
v___x_1927_ = lean_apply_1(v_snd_1914_, v___y_1925_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__2___redArg(v_fst_1858_, v___x_1927_, v___y_1864_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
lean_dec(v___y_1928_);
v___x_1930_ = l_Lean_Expr_mvarId_x21(v___y_1925_);
lean_dec(v___y_1925_);
if (v_isShared_1917_ == 0)
{
lean_ctor_set_tag(v___x_1916_, 1);
lean_ctor_set(v___x_1916_, 1, v___x_1879_);
lean_ctor_set(v___x_1916_, 0, v___x_1930_);
v___x_1932_ = v___x_1916_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1930_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v___x_1879_);
v___x_1932_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1932_, v___y_1860_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
}
}
else
{
uint8_t v_tag_1936_; 
lean_del_object(v___x_1916_);
lean_dec(v_snd_1914_);
lean_dec(v_fst_1858_);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___y_1925_, v_tag_1936_};
return _res;
}
}
else
{
lean_del_object(v___x_1916_);
lean_dec(v_snd_1914_);
lean_dec(v_fst_1913_);
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
struct lean_results_1 _res = {v___y_1920_, v___y_1921_};
return _res;
}
}
else
{
lean_object* v___x_1937_; 
lean_dec(v___x_1918_);
lean_del_object(v___x_1916_);
lean_dec(v_snd_1914_);
lean_dec(v_fst_1913_);
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v___x_1937_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4, &l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___closed__4);
return l_panic___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__3(v___x_1937_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
}
}
}
else
{
uint8_t v_tag_1941_; 
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1911_, v_tag_1941_};
return _res;
}
}
else
{
uint8_t v_tag_1942_; 
lean_dec(v___y_1887_);
lean_dec_ref_known(v___x_1880_, 2);
lean_dec(v_a_1871_);
lean_dec(v___y_1868_);
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v___x_1853_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v_tag_1942_ = 1;
struct lean_results_1 _res = {v___y_1894_, v_tag_1942_};
return _res;
}
}
else
{
uint8_t v_tag_1943_; 
lean_dec_ref_known(v___x_1880_, 2);
lean_dec(v_a_1871_);
lean_dec(v___y_1868_);
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v___x_1853_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v_tag_1943_ = 1;
struct lean_results_1 _res = {v___y_1887_, v_tag_1943_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1946_; uint8_t v_tag_1947_; 
lean_dec(v___y_1868_);
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v___x_1853_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v_a_1946_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_a_1946_);
lean_dec_ref_known(v___x_1870_, 1);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v_a_1946_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v_fst_1858_);
lean_dec_ref(v_target_1856_);
lean_dec_ref(v_hyps_1855_);
lean_dec(v_hyp_1854_);
lean_dec_ref(v___x_1853_);
lean_dec_ref(v_00_u03c3s_1852_);
lean_dec(v_u_1851_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1868_, v_tag_1948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___boxed(lean_object** _args){
lean_object* v___x_1949_ = _args[0];
lean_object* v___x_1950_ = _args[1];
lean_object* v___x_1951_ = _args[2];
lean_object* v_u_1952_ = _args[3];
lean_object* v_00_u03c3s_1953_ = _args[4];
lean_object* v___x_1954_ = _args[5];
lean_object* v_hyp_1955_ = _args[6];
lean_object* v_hyps_1956_ = _args[7];
lean_object* v_target_1957_ = _args[8];
lean_object* v_args_1958_ = _args[9];
lean_object* v_fst_1959_ = _args[10];
lean_object* v___y_1960_ = _args[11];
lean_object* v___y_1961_ = _args[12];
lean_object* v___y_1962_ = _args[13];
lean_object* v___y_1963_ = _args[14];
lean_object* v___y_1964_ = _args[15];
lean_object* v___y_1965_ = _args[16];
lean_object* v___y_1966_ = _args[17];
lean_object* v___y_1967_ = _args[18];
lean_object* v___y_1968_ = _args[19];
_start:
{
uint8_t v___x_7759__boxed_1969_; lean_object* v_res_1970_; 
v___x_7759__boxed_1969_ = lean_unbox(v___x_1951_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0(v___x_1949_, v___x_1950_, v___x_7759__boxed_1969_, v_u_1952_, v_00_u03c3s_1953_, v___x_1954_, v_hyp_1955_, v_hyps_1956_, v_target_1957_, v_args_1958_, v_fst_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_);
v_res_1970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1970_, 0, _res.v0);
}
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
lean_dec_ref(v_args_1958_);
return v_res_1970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure(lean_object* v_x_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; 
v___x_1994_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn___closed__1_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2_));
v___x_1995_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1));
lean_inc(v_x_1984_);
v___x_1996_ = l_Lean_Syntax_isOfKind(v_x_1984_, v___x_1995_);
if (v___x_1996_ == 0)
{
lean_dec(v_x_1984_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; uint8_t v___x_2002_; 
v___x_1999_ = lean_unsigned_to_nat(1u);
v___x_2000_ = l_Lean_Syntax_getArg(v_x_1984_, v___x_1999_);
v___x_2001_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__4));
lean_inc(v___x_2000_);
v___x_2002_ = l_Lean_Syntax_isOfKind(v___x_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_dec(v___x_2000_);
lean_dec(v_x_1984_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2005_ = lean_unsigned_to_nat(0u);
v___x_2006_ = lean_unsigned_to_nat(2u);
v___x_2007_ = l_Lean_Syntax_getArg(v_x_1984_, v___x_2006_);
v___x_2008_ = l_Lean_Syntax_matchesNull(v___x_2007_, v___x_2005_);
if (v___x_2008_ == 0)
{
lean_dec(v___x_2000_);
lean_dec(v_x_1984_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__0___redArg();
}
else
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v_hyp_2014_; lean_object* v_args_2015_; lean_object* v___y_2016_; uint8_t v___y_2017_; 
v___x_2011_ = l_Lean_Syntax_getArg(v___x_2000_, v___x_2005_);
v___x_2012_ = l_Lean_Syntax_getArg(v___x_2000_, v___x_1999_);
lean_dec(v___x_2000_);
v___x_2013_ = lean_unsigned_to_nat(4u);
v_hyp_2014_ = l_Lean_Syntax_getArg(v_x_1984_, v___x_2013_);
lean_dec(v_x_1984_);
v_args_2015_ = l_Lean_Syntax_getArgs(v___x_2012_);
lean_dec(v___x_2012_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(v_a_1986_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
v___y_2016_ = _res.v0;
v___y_2017_ = _res.v1;
}
if (v___y_2017_ == 0)
{
lean_object* v_snd_2018_; lean_object* v_fst_2019_; lean_object* v_u_2020_; lean_object* v_00_u03c3s_2021_; lean_object* v_hyps_2022_; lean_object* v_target_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v___f_2027_; 
v_snd_2018_ = lean_ctor_get(v___y_2016_, 1);
lean_inc(v_snd_2018_);
v_fst_2019_ = lean_ctor_get(v___y_2016_, 0);
lean_inc_n(v_fst_2019_, 2);
lean_dec(v___y_2016_);
v_u_2020_ = lean_ctor_get(v_snd_2018_, 0);
lean_inc(v_u_2020_);
v_00_u03c3s_2021_ = lean_ctor_get(v_snd_2018_, 1);
lean_inc_ref(v_00_u03c3s_2021_);
v_hyps_2022_ = lean_ctor_get(v_snd_2018_, 2);
lean_inc_ref(v_hyps_2022_);
v_target_2023_ = lean_ctor_get(v_snd_2018_, 3);
lean_inc_ref(v_target_2023_);
lean_dec(v_snd_2018_);
v___x_2024_ = lean_box(0);
v___x_2025_ = 0;
v___x_2026_ = lean_box(v___x_2025_);
v___f_2027_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___lam__0___boxed), 20, 11);
lean_closure_set(v___f_2027_, 0, v___x_2011_);
lean_closure_set(v___f_2027_, 1, v___x_2024_);
lean_closure_set(v___f_2027_, 2, v___x_2026_);
lean_closure_set(v___f_2027_, 3, v_u_2020_);
lean_closure_set(v___f_2027_, 4, v_00_u03c3s_2021_);
lean_closure_set(v___f_2027_, 5, v___x_1994_);
lean_closure_set(v___f_2027_, 6, v_hyp_2014_);
lean_closure_set(v___f_2027_, 7, v_hyps_2022_);
lean_closure_set(v___f_2027_, 8, v_target_2023_);
lean_closure_set(v___f_2027_, 9, v_args_2015_);
lean_closure_set(v___f_2027_, 10, v_fst_2019_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize_spec__4___redArg(v_fst_2019_, v___f_2027_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
}
else
{
uint8_t v_tag_2030_; 
lean_dec_ref(v_args_2015_);
lean_dec(v_hyp_2014_);
lean_dec(v___x_2011_);
v_tag_2030_ = 1;
struct lean_results_1 _res = {v___y_2016_, v_tag_2030_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___boxed(lean_object* v_x_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_){
_start:
{
lean_object* v_res_2041_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure(v_x_2031_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_);
v_res_2041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2041_, 0, _res.v0);
}
lean_dec(v_a_2039_);
lean_dec_ref(v_a_2038_);
lean_dec(v_a_2037_);
lean_dec_ref(v_a_2036_);
lean_dec(v_a_2035_);
lean_dec_ref(v_a_2034_);
lean_dec(v_a_2033_);
lean_dec_ref(v_a_2032_);
return v_res_2041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1(){
_start:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2051_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2052_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___closed__1));
v___x_2053_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___closed__1));
v___x_2054_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2051_, v___x_2052_, v___x_2053_, v___x_2054_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___boxed(lean_object* v_a_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1();
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
return v_res_2058_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_initFn_00___x40_Lean_Elab_Tactic_Do_ProofMode_Specialize_1458348229____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMSpecialize__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Specialize_0__Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMspecializePure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_ProofMode_Specialize(builtin);
}
#ifdef __cplusplus
}
#endif
