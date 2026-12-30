// Lean compiler output
// Module: Lean.Elab.Tactic.Calc
// Imports: public import Lean.Elab.Calc public import Lean.Elab.Tactic.ElabTerm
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
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkCalcStepViews(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_throwCalcFailure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabCalcSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_ensureHasTypeWithErrorMsgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_getCalcRelation_x3f___redArg(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkCalcTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_runTermElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withCollectingNewGoalsFrom(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_pushGoals___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_closeMainGoalUsing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "step"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Elab.Tactic.Calc"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Elab.Tactic.evalCalc"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___lam__2___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___lam__2___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "calcTactic"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalCalc___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalCalc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 188, 49, 237, 47, 139, 25, 127)}};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "calcSteps"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalCalc___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalCalc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(115, 10, 254, 10, 206, 238, 242, 161)}};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_evalCalc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "calc"};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalCalc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__5_value),LEAN_SCALAR_PTR_LITERAL(106, 115, 195, 202, 19, 184, 143, 94)}};
static const lean_object* l_Lean_Elab_Tactic_evalCalc___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "evalCalc"};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalCalc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(42, 16, 105, 192, 5, 134, 77, 195)}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Elaborator for the `calc` tactic mode variant."};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(15) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(34) << 1) | 1)),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__1_value),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(15) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(15) << 1) | 1)),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__4_value),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___boxed(lean_object* v_00_u03b1_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0(v_00_u03b1_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg(lean_object* v_e_32_, lean_object* v___y_33_){
_start:
{
uint8_t v___x_35_; 
v___x_35_ = l_Lean_Expr_hasMVar(v_e_32_);
if (v___x_35_ == 0)
{
uint8_t v_tag_36_; 
v_tag_36_ = 0;
struct lean_results_1 _res = {v_e_32_, v_tag_36_};
return _res;
}
else
{
lean_object* v___x_37_; lean_object* v_mctx_38_; lean_object* v___x_39_; lean_object* v_fst_40_; lean_object* v_snd_41_; lean_object* v___x_42_; lean_object* v_cache_43_; lean_object* v_zetaDeltaFVarIds_44_; lean_object* v_postponed_45_; lean_object* v_diag_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_55_; 
v___x_37_ = lean_st_ref_get(v___y_33_);
v_mctx_38_ = lean_ctor_get(v___x_37_, 0);
lean_inc_ref(v_mctx_38_);
lean_dec(v___x_37_);
v___x_39_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_32_, v_mctx_38_);
v_fst_40_ = lean_ctor_get(v___x_39_, 0);
lean_inc(v_fst_40_);
v_snd_41_ = lean_ctor_get(v___x_39_, 1);
lean_inc(v_snd_41_);
lean_dec_ref(v___x_39_);
v___x_42_ = lean_st_ref_take(v___y_33_);
v_cache_43_ = lean_ctor_get(v___x_42_, 1);
v_zetaDeltaFVarIds_44_ = lean_ctor_get(v___x_42_, 2);
v_postponed_45_ = lean_ctor_get(v___x_42_, 3);
v_diag_46_ = lean_ctor_get(v___x_42_, 4);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_55_ == 0)
{
lean_object* v_unused_56_; 
v_unused_56_ = lean_ctor_get(v___x_42_, 0);
lean_dec(v_unused_56_);
v___x_48_ = v___x_42_;
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_diag_46_);
lean_inc(v_postponed_45_);
lean_inc(v_zetaDeltaFVarIds_44_);
lean_inc(v_cache_43_);
lean_dec(v___x_42_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_51_; 
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 0, v_snd_41_);
v___x_51_ = v___x_48_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_snd_41_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_cache_43_);
lean_ctor_set(v_reuseFailAlloc_54_, 2, v_zetaDeltaFVarIds_44_);
lean_ctor_set(v_reuseFailAlloc_54_, 3, v_postponed_45_);
lean_ctor_set(v_reuseFailAlloc_54_, 4, v_diag_46_);
v___x_51_ = v_reuseFailAlloc_54_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
lean_object* v___x_52_; uint8_t v_tag_53_; 
v___x_52_ = lean_st_ref_put(v___y_33_, v___x_51_);
v_tag_53_ = 0;
struct lean_results_1 _res = {v_fst_40_, v_tag_53_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg___boxed(lean_object* v_e_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg(v_e_57_, v___y_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v___y_58_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1(lean_object* v_e_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg(v_e_61_, v___y_67_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___boxed(lean_object* v_e_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1(v_e_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
return v_res_83_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0(void){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
return v___x_84_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2(lean_object* v_msg_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v___x_93_; lean_object* v___x_7866__overap_94_; lean_object* v___x_95_; 
v___x_93_ = lean_obj_once(&l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0, &l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0_once, _init_l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___closed__0);
v___x_7866__overap_94_ = lean_panic_fn_borrowed(v___x_93_, v_msg_85_);
lean_inc(v___y_91_);
lean_inc_ref(v___y_90_);
lean_inc(v___y_89_);
lean_inc_ref(v___y_88_);
lean_inc(v___y_87_);
lean_inc_ref(v___y_86_);
v___x_95_ = lean_apply_7(v___x_7866__overap_94_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_95_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_95_);
lean_dec_ref(v___x_95_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2___boxed(lean_object* v_msg_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2(v_msg_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__0(lean_object* v_a_105_, lean_object* v_x_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
return l_Lean_Elab_Term_throwCalcFailure___redArg(v_a_105_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__0___boxed(lean_object* v_a_116_, lean_object* v_x_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__0(v_a_116_, v_x_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v_x_117_);
lean_dec_ref(v_a_116_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__1(lean_object* v_a_126_, lean_object* v_x_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
return l_Lean_Elab_Term_throwCalcFailure___redArg(v_a_126_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__1___boxed(lean_object* v_a_137_, lean_object* v_x_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__1(v_a_137_, v_x_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v_x_138_);
lean_dec_ref(v_a_137_);
return v_res_146_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_151_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___lam__2___closed__3));
v___x_152_ = lean_unsigned_to_nat(65u);
v___x_153_ = lean_unsigned_to_nat(32u);
v___x_154_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___lam__2___closed__2));
v___x_155_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___lam__2___closed__1));
v___x_156_ = l_mkPanicMessageWithDecl(v___x_155_, v___x_154_, v___x_153_, v___x_152_, v___x_151_);
return v___x_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__2(lean_object* v_a_157_, lean_object* v___x_158_, lean_object* v___f_159_, lean_object* v___f_160_, lean_object* v___x_161_, lean_object* v_tag_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
lean_object* v___y_170_; uint8_t v___y_171_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalcSteps(v_a_157_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v_fst_172_; lean_object* v_snd_173_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_180_; lean_object* v_a_185_; lean_object* v___y_190_; uint8_t v___y_191_; 
v_fst_172_ = lean_ctor_get(v___y_170_, 0);
lean_inc(v_fst_172_);
v_snd_173_ = lean_ctor_get(v___y_170_, 1);
lean_inc_n(v_snd_173_, 2);
lean_dec(v___y_170_);
lean_inc_ref(v___x_158_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_snd_173_, v___x_158_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
if (v___y_191_ == 0)
{
uint8_t v___x_192_; 
v___x_192_ = lean_unbox(v___y_190_);
lean_dec(v___y_190_);
if (v___x_192_ == 0)
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v_snd_173_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
if (lean_obj_tag(v___y_193_) == 1)
{
lean_object* v_val_195_; lean_object* v_snd_196_; lean_object* v_fst_197_; lean_object* v_snd_198_; lean_object* v___y_199_; uint8_t v___y_200_; 
v_val_195_ = lean_ctor_get(v___y_193_, 0);
lean_inc(v_val_195_);
lean_dec_ref_known(v___y_193_, 1);
v_snd_196_ = lean_ctor_get(v_val_195_, 1);
lean_inc(v_snd_196_);
lean_dec(v_val_195_);
v_fst_197_ = lean_ctor_get(v_snd_196_, 0);
lean_inc(v_fst_197_);
v_snd_198_ = lean_ctor_get(v_snd_196_, 1);
lean_inc(v_snd_198_);
lean_dec(v_snd_196_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v___x_158_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
if (lean_obj_tag(v___y_199_) == 1)
{
lean_object* v_val_201_; lean_object* v_snd_202_; lean_object* v_fst_203_; lean_object* v_fst_204_; lean_object* v_snd_205_; lean_object* v___x_206_; 
v_val_201_ = lean_ctor_get(v___y_199_, 0);
lean_inc(v_val_201_);
lean_dec_ref_known(v___y_199_, 1);
v_snd_202_ = lean_ctor_get(v_val_201_, 1);
lean_inc(v_snd_202_);
v_fst_203_ = lean_ctor_get(v_val_201_, 0);
lean_inc(v_fst_203_);
lean_dec(v_val_201_);
v_fst_204_ = lean_ctor_get(v_snd_202_, 0);
lean_inc(v_fst_204_);
v_snd_205_ = lean_ctor_get(v_snd_202_, 1);
lean_inc(v_snd_205_);
lean_dec(v_snd_202_);
lean_inc(v_snd_198_);
v___x_206_ = lean_infer_type(v_snd_198_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
if (lean_ptr_tag(v___x_206_) == 0)
{
lean_object* v_a_207_; lean_object* v___x_208_; 
v_a_207_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_a_207_);
lean_dec_ref_known(v___x_206_, 1);
lean_inc(v_fst_204_);
v___x_208_ = lean_infer_type(v_fst_204_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
if (lean_ptr_tag(v___x_208_) == 0)
{
lean_object* v_a_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v_a_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_a_209_);
lean_dec_ref_known(v___x_208_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_197_, v_fst_204_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
uint8_t v___x_212_; 
v___x_212_ = lean_unbox(v___y_210_);
lean_dec(v___y_210_);
if (v___x_212_ == 0)
{
lean_dec(v_a_209_);
lean_dec(v_a_207_);
lean_dec(v_snd_205_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_snd_173_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
v___y_175_ = v___y_163_;
v___y_176_ = v___y_164_;
v___y_177_ = v___y_165_;
v___y_178_ = v___y_166_;
v___y_179_ = v___y_167_;
v___y_180_ = v___y_168_;
goto v___jp_174_;
}
else
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_207_, v_a_209_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
uint8_t v___x_215_; 
v___x_215_ = lean_unbox(v___y_213_);
lean_dec(v___y_213_);
if (v___x_215_ == 0)
{
lean_dec(v_snd_205_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_snd_173_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
v___y_175_ = v___y_163_;
v___y_176_ = v___y_164_;
v___y_177_ = v___y_165_;
v___y_178_ = v___y_166_;
v___y_179_ = v___y_167_;
v___y_180_ = v___y_168_;
goto v___jp_174_;
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v___x_216_ = l_Lean_mkAppB(v_fst_203_, v_snd_198_, v_snd_205_);
v___x_217_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___lam__2___closed__0));
v___x_218_ = l_Lean_Name_mkStr2(v___x_161_, v___x_217_);
v___x_219_ = l_Lean_Name_append(v_tag_162_, v___x_218_);
lean_inc_ref(v___x_216_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_216_, v___x_219_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v___y_222_; uint8_t v___y_223_; 
lean_inc(v_fst_172_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcTrans(v_fst_172_, v_snd_173_, v___y_220_, v___x_216_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
lean_dec(v_snd_173_);
if (v___y_223_ == 0)
{
lean_object* v_fst_224_; lean_object* v_snd_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
v_fst_224_ = lean_ctor_get(v___y_222_, 0);
lean_inc(v_fst_224_);
v_snd_225_ = lean_ctor_get(v___y_222_, 1);
lean_inc(v_snd_225_);
lean_dec(v___y_222_);
lean_inc_ref(v___x_158_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_snd_225_, v___x_158_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
uint8_t v___x_228_; 
v___x_228_ = lean_unbox(v___y_226_);
lean_dec(v___y_226_);
if (v___x_228_ == 0)
{
lean_dec(v_fst_224_);
v___y_175_ = v___y_163_;
v___y_176_ = v___y_164_;
v___y_177_ = v___y_165_;
v___y_178_ = v___y_166_;
v___y_179_ = v___y_167_;
v___y_180_ = v___y_168_;
goto v___jp_174_;
}
else
{
uint8_t v_tag_229_; 
lean_dec(v_fst_172_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_229_ = 0;
struct lean_results_1 _res = {v_fst_224_, v_tag_229_};
return _res;
}
}
else
{
lean_dec(v_fst_224_);
v_a_185_ = v___y_226_;
goto v___jp_184_;
}
}
else
{
v_a_185_ = v___y_222_;
goto v___jp_184_;
}
}
else
{
lean_dec_ref(v___x_216_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
struct lean_results_1 _res = {v___y_220_, v___y_221_};
return _res;
}
}
}
else
{
uint8_t v_tag_230_; 
lean_dec(v_snd_205_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_230_};
return _res;
}
}
}
else
{
uint8_t v_tag_231_; 
lean_dec(v_a_209_);
lean_dec(v_a_207_);
lean_dec(v_snd_205_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_231_};
return _res;
}
}
else
{
lean_dec(v_a_207_);
lean_dec(v_snd_205_);
lean_dec(v_fst_204_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_fst_197_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_208_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_208_);
lean_dec_ref(v___x_208_);
return _res;
}
}
else
{
lean_dec(v_snd_205_);
lean_dec(v_fst_204_);
lean_dec(v_fst_203_);
lean_dec(v_snd_198_);
lean_dec(v_fst_197_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_206_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_206_);
lean_dec_ref(v___x_206_);
return _res;
}
}
else
{
lean_dec(v___y_199_);
lean_dec(v_snd_198_);
lean_dec(v_fst_197_);
lean_dec(v_snd_173_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
v___y_175_ = v___y_163_;
v___y_176_ = v___y_164_;
v___y_177_ = v___y_165_;
v___y_178_ = v___y_166_;
v___y_179_ = v___y_167_;
v___y_180_ = v___y_168_;
goto v___jp_174_;
}
}
else
{
uint8_t v_tag_232_; 
lean_dec(v_snd_198_);
lean_dec(v_fst_197_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_232_ = 1;
struct lean_results_1 _res = {v___y_199_, v_tag_232_};
return _res;
}
}
else
{
lean_object* v___x_233_; 
lean_dec(v___y_193_);
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v___x_233_ = lean_obj_once(&l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4, &l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4_once, _init_l_Lean_Elab_Tactic_evalCalc___lam__2___closed__4);
return l_panic___at___00Lean_Elab_Tactic_evalCalc_spec__2(v___x_233_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
}
}
else
{
uint8_t v_tag_236_; 
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_236_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_236_};
return _res;
}
}
else
{
uint8_t v_tag_237_; 
lean_dec(v_snd_173_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_237_ = 0;
struct lean_results_1 _res = {v_fst_172_, v_tag_237_};
return _res;
}
}
else
{
uint8_t v_tag_238_; 
lean_dec(v_snd_173_);
lean_dec(v_fst_172_);
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___y_190_, v_tag_238_};
return _res;
}
v___jp_174_:
{
lean_object* v___x_181_; 
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_158_);
return l_Lean_Elab_Term_ensureHasTypeWithErrorMsgs(v___x_181_, v_fst_172_, v___f_159_, v___f_160_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
}
v___jp_184_:
{
uint8_t v___x_186_; 
v___x_186_ = l_Lean_Exception_isInterrupt(v_a_185_);
if (v___x_186_ == 0)
{
uint8_t v___x_187_; 
lean_inc_ref(v_a_185_);
v___x_187_ = l_Lean_Exception_isRuntime(v_a_185_);
if (v___x_187_ == 0)
{
lean_dec_ref(v_a_185_);
v___y_175_ = v___y_163_;
v___y_176_ = v___y_164_;
v___y_177_ = v___y_165_;
v___y_178_ = v___y_166_;
v___y_179_ = v___y_167_;
v___y_180_ = v___y_168_;
goto v___jp_174_;
}
else
{
uint8_t v_tag_188_; 
lean_dec(v_fst_172_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_188_ = 1;
struct lean_results_1 _res = {v_a_185_, v_tag_188_};
return _res;
}
}
else
{
uint8_t v_tag_189_; 
lean_dec(v_fst_172_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_189_ = 1;
struct lean_results_1 _res = {v_a_185_, v_tag_189_};
return _res;
}
}
}
else
{
uint8_t v_tag_239_; 
lean_dec(v_tag_162_);
lean_dec_ref(v___x_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___x_158_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_170_, v_tag_239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__2___boxed(lean_object* v_a_240_, lean_object* v___x_241_, lean_object* v___f_242_, lean_object* v___f_243_, lean_object* v___x_244_, lean_object* v_tag_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__2(v_a_240_, v___x_241_, v___f_242_, v___f_243_, v___x_244_, v_tag_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec_ref(v_a_240_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__3(lean_object* v_steps_254_, lean_object* v_target_255_, lean_object* v___x_256_, lean_object* v_tag_257_, lean_object* v___x_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___y_268_; uint8_t v___y_269_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcStepViews(v_steps_254_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v___f_270_; lean_object* v___f_271_; lean_object* v___y_272_; uint8_t v___y_273_; lean_object* v___x_274_; lean_object* v___f_275_; uint8_t v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
lean_inc_n(v___y_268_, 2);
v___f_270_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__0___boxed), 9, 1);
lean_closure_set(v___f_270_, 0, v___y_268_);
v___f_271_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__1___boxed), 9, 1);
lean_closure_set(v___f_271_, 0, v___y_268_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_evalCalc_spec__1___redArg(v_target_255_, v___y_264_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
v___x_274_ = l_Lean_Expr_consumeMData(v___y_272_);
lean_dec(v___y_272_);
lean_inc(v_tag_257_);
v___f_275_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__2___boxed), 13, 6);
lean_closure_set(v___f_275_, 0, v___y_268_);
lean_closure_set(v___f_275_, 1, v___x_274_);
lean_closure_set(v___f_275_, 2, v___f_270_);
lean_closure_set(v___f_275_, 3, v___f_271_);
lean_closure_set(v___f_275_, 4, v___x_256_);
lean_closure_set(v___f_275_, 5, v_tag_257_);
v___x_276_ = 0;
v___x_277_ = lean_box(v___x_276_);
v___x_278_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_runTermElab___boxed), 12, 3);
lean_closure_set(v___x_278_, 0, lean_box(0));
lean_closure_set(v___x_278_, 1, v___f_275_);
lean_closure_set(v___x_278_, 2, v___x_277_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withCollectingNewGoalsFrom(v___x_278_, v_tag_257_, v___x_258_, v___x_276_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
lean_object* v_fst_281_; lean_object* v_snd_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
v_fst_281_ = lean_ctor_get(v___y_279_, 0);
lean_inc(v_fst_281_);
v_snd_282_ = lean_ctor_get(v___y_279_, 1);
lean_inc(v_snd_282_);
lean_dec(v___y_279_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_pushGoals___redArg(v_snd_282_, v___y_260_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
uint8_t v_tag_285_; 
lean_dec(v___y_283_);
v_tag_285_ = 0;
struct lean_results_1 _res = {v_fst_281_, v_tag_285_};
return _res;
}
else
{
uint8_t v_tag_286_; 
lean_dec(v_fst_281_);
v_tag_286_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_286_};
return _res;
}
}
else
{
uint8_t v_tag_287_; 
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_287_};
return _res;
}
}
else
{
uint8_t v_tag_288_; 
lean_dec(v___x_258_);
lean_dec(v_tag_257_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v_target_255_);
v_tag_288_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__3___boxed(lean_object* v_steps_289_, lean_object* v_target_290_, lean_object* v___x_291_, lean_object* v_tag_292_, lean_object* v___x_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__3(v_steps_289_, v_target_290_, v___x_291_, v_tag_292_, v___x_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
lean_dec(v___y_295_);
lean_dec_ref(v___y_294_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__4(lean_object* v_a_304_, lean_object* v_trees_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v___x_315_; 
lean_inc(v___y_313_);
lean_inc_ref(v___y_312_);
lean_inc(v___y_311_);
lean_inc_ref(v___y_310_);
lean_inc(v___y_309_);
lean_inc_ref(v___y_308_);
lean_inc(v___y_307_);
lean_inc_ref(v___y_306_);
v___x_315_ = lean_apply_9(v_a_304_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, lean_box(0));
if (lean_ptr_tag(v___x_315_) == 0)
{
lean_object* v_a_316_; lean_object* v___x_317_; uint8_t v_tag_318_; 
v_a_316_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_a_316_);
lean_dec_ref_known(v___x_315_, 1);
v___x_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_317_, 0, v_a_316_);
lean_ctor_set(v___x_317_, 1, v_trees_305_);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
else
{
lean_object* v_a_319_; uint8_t v_tag_320_; 
lean_dec_ref(v_trees_305_);
v_a_319_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_a_319_);
lean_dec_ref_known(v___x_315_, 1);
v_tag_320_ = 1;
struct lean_results_1 _res = {v_a_319_, v_tag_320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__4___boxed(lean_object* v_a_321_, lean_object* v_trees_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
lean_object* v_res_332_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__4(v_a_321_, v_trees_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v_res_332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_332_, 0, _res.v0);
}
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
return v_res_332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0(lean_object* v___y_333_, lean_object* v_mkInfoTree_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v_a_342_, lean_object* v_a_x3f_343_){
_start:
{
lean_object* v___x_345_; lean_object* v_infoState_346_; lean_object* v_trees_347_; lean_object* v___x_348_; 
v___x_345_ = lean_st_ref_get(v___y_333_);
v_infoState_346_ = lean_ctor_get(v___x_345_, 8);
lean_inc_ref(v_infoState_346_);
lean_dec(v___x_345_);
v_trees_347_ = lean_ctor_get(v_infoState_346_, 2);
lean_inc_ref(v_trees_347_);
lean_dec_ref(v_infoState_346_);
lean_inc(v___y_333_);
lean_inc_ref(v___y_341_);
lean_inc(v___y_340_);
lean_inc_ref(v___y_339_);
lean_inc(v___y_338_);
lean_inc_ref(v___y_337_);
lean_inc(v___y_336_);
lean_inc_ref(v___y_335_);
v___x_348_ = lean_apply_10(v_mkInfoTree_334_, v_trees_347_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_333_, lean_box(0));
if (lean_ptr_tag(v___x_348_) == 0)
{
lean_object* v_a_349_; lean_object* v___x_350_; lean_object* v_infoState_351_; lean_object* v_env_352_; lean_object* v_nextMacroScope_353_; lean_object* v_ngen_354_; lean_object* v_auxDeclNGen_355_; lean_object* v_traceState_356_; lean_object* v_cache_357_; lean_object* v_recordedDeps_358_; lean_object* v_messages_359_; lean_object* v_snapshotTasks_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_382_; 
v_a_349_ = lean_ctor_get(v___x_348_, 0);
lean_inc(v_a_349_);
lean_dec_ref_known(v___x_348_, 1);
v___x_350_ = lean_st_ref_take(v___y_333_);
v_infoState_351_ = lean_ctor_get(v___x_350_, 8);
v_env_352_ = lean_ctor_get(v___x_350_, 0);
v_nextMacroScope_353_ = lean_ctor_get(v___x_350_, 1);
v_ngen_354_ = lean_ctor_get(v___x_350_, 2);
v_auxDeclNGen_355_ = lean_ctor_get(v___x_350_, 3);
v_traceState_356_ = lean_ctor_get(v___x_350_, 4);
v_cache_357_ = lean_ctor_get(v___x_350_, 5);
v_recordedDeps_358_ = lean_ctor_get(v___x_350_, 6);
v_messages_359_ = lean_ctor_get(v___x_350_, 7);
v_snapshotTasks_360_ = lean_ctor_get(v___x_350_, 9);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_382_ == 0)
{
v___x_362_ = v___x_350_;
v_isShared_363_ = v_isSharedCheck_382_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_snapshotTasks_360_);
lean_inc(v_infoState_351_);
lean_inc(v_messages_359_);
lean_inc(v_recordedDeps_358_);
lean_inc(v_cache_357_);
lean_inc(v_traceState_356_);
lean_inc(v_auxDeclNGen_355_);
lean_inc(v_ngen_354_);
lean_inc(v_nextMacroScope_353_);
lean_inc(v_env_352_);
lean_dec(v___x_350_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_382_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
uint8_t v_enabled_364_; lean_object* v_assignment_365_; lean_object* v_lazyAssignment_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_380_; 
v_enabled_364_ = lean_ctor_get_uint8(v_infoState_351_, sizeof(void*)*3);
v_assignment_365_ = lean_ctor_get(v_infoState_351_, 0);
v_lazyAssignment_366_ = lean_ctor_get(v_infoState_351_, 1);
v_isSharedCheck_380_ = !lean_is_exclusive(v_infoState_351_);
if (v_isSharedCheck_380_ == 0)
{
lean_object* v_unused_381_; 
v_unused_381_ = lean_ctor_get(v_infoState_351_, 2);
lean_dec(v_unused_381_);
v___x_368_ = v_infoState_351_;
v_isShared_369_ = v_isSharedCheck_380_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_lazyAssignment_366_);
lean_inc(v_assignment_365_);
lean_dec(v_infoState_351_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_380_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_373_; 
v___x_370_ = lean_box(0);
v___x_371_ = l_Lean_PersistentArray_push___redArg(v_a_342_, v_a_349_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 2, v___x_371_);
v___x_373_ = v___x_368_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_assignment_365_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v_lazyAssignment_366_);
lean_ctor_set(v_reuseFailAlloc_379_, 2, v___x_371_);
lean_ctor_set_uint8(v_reuseFailAlloc_379_, sizeof(void*)*3, v_enabled_364_);
v___x_373_ = v_reuseFailAlloc_379_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
lean_object* v___x_375_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 8, v___x_373_);
v___x_375_ = v___x_362_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_env_352_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_nextMacroScope_353_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_ngen_354_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v_auxDeclNGen_355_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_traceState_356_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_cache_357_);
lean_ctor_set(v_reuseFailAlloc_378_, 6, v_recordedDeps_358_);
lean_ctor_set(v_reuseFailAlloc_378_, 7, v_messages_359_);
lean_ctor_set(v_reuseFailAlloc_378_, 8, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_378_, 9, v_snapshotTasks_360_);
v___x_375_ = v_reuseFailAlloc_378_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_376_; uint8_t v_tag_377_; 
v___x_376_ = lean_st_ref_put(v___y_333_, v___x_375_);
v_tag_377_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_377_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_383_; uint8_t v_tag_384_; 
lean_dec_ref(v_a_342_);
v_a_383_ = lean_ctor_get(v___x_348_, 0);
lean_inc(v_a_383_);
lean_dec_ref_known(v___x_348_, 1);
v_tag_384_ = 1;
struct lean_results_1 _res = {v_a_383_, v_tag_384_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0___boxed(lean_object* v___y_385_, lean_object* v_mkInfoTree_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v_a_394_, lean_object* v_a_x3f_395_, lean_object* v___y_396_){
_start:
{
lean_object* v_res_397_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0(v___y_385_, v_mkInfoTree_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v_a_394_, v_a_x3f_395_);
v_res_397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_397_, 0, _res.v0);
}
lean_dec(v_a_x3f_395_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_385_);
return v_res_397_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_unsigned_to_nat(32u);
v___x_399_ = lean_mk_empty_array_with_capacity(v___x_398_);
v___x_400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
return v___x_400_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_401_ = ((size_t)5ULL);
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_unsigned_to_nat(32u);
v___x_404_ = lean_mk_empty_array_with_capacity(v___x_403_);
v___x_405_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__0);
v___x_406_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_406_, 0, v___x_405_);
lean_ctor_set(v___x_406_, 1, v___x_404_);
lean_ctor_set(v___x_406_, 2, v___x_402_);
lean_ctor_set(v___x_406_, 3, v___x_402_);
lean_ctor_set_usize(v___x_406_, 4, v___x_401_);
return v___x_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg(lean_object* v___y_407_){
_start:
{
lean_object* v___x_409_; lean_object* v_infoState_410_; lean_object* v_trees_411_; lean_object* v___x_412_; lean_object* v_infoState_413_; lean_object* v_env_414_; lean_object* v_nextMacroScope_415_; lean_object* v_ngen_416_; lean_object* v_auxDeclNGen_417_; lean_object* v_traceState_418_; lean_object* v_cache_419_; lean_object* v_recordedDeps_420_; lean_object* v_messages_421_; lean_object* v_snapshotTasks_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_443_; 
v___x_409_ = lean_st_ref_get(v___y_407_);
v_infoState_410_ = lean_ctor_get(v___x_409_, 8);
lean_inc_ref(v_infoState_410_);
lean_dec(v___x_409_);
v_trees_411_ = lean_ctor_get(v_infoState_410_, 2);
lean_inc_ref(v_trees_411_);
lean_dec_ref(v_infoState_410_);
v___x_412_ = lean_st_ref_take(v___y_407_);
v_infoState_413_ = lean_ctor_get(v___x_412_, 8);
v_env_414_ = lean_ctor_get(v___x_412_, 0);
v_nextMacroScope_415_ = lean_ctor_get(v___x_412_, 1);
v_ngen_416_ = lean_ctor_get(v___x_412_, 2);
v_auxDeclNGen_417_ = lean_ctor_get(v___x_412_, 3);
v_traceState_418_ = lean_ctor_get(v___x_412_, 4);
v_cache_419_ = lean_ctor_get(v___x_412_, 5);
v_recordedDeps_420_ = lean_ctor_get(v___x_412_, 6);
v_messages_421_ = lean_ctor_get(v___x_412_, 7);
v_snapshotTasks_422_ = lean_ctor_get(v___x_412_, 9);
v_isSharedCheck_443_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_443_ == 0)
{
v___x_424_ = v___x_412_;
v_isShared_425_ = v_isSharedCheck_443_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_snapshotTasks_422_);
lean_inc(v_infoState_413_);
lean_inc(v_messages_421_);
lean_inc(v_recordedDeps_420_);
lean_inc(v_cache_419_);
lean_inc(v_traceState_418_);
lean_inc(v_auxDeclNGen_417_);
lean_inc(v_ngen_416_);
lean_inc(v_nextMacroScope_415_);
lean_inc(v_env_414_);
lean_dec(v___x_412_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_443_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
uint8_t v_enabled_426_; lean_object* v_assignment_427_; lean_object* v_lazyAssignment_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_441_; 
v_enabled_426_ = lean_ctor_get_uint8(v_infoState_413_, sizeof(void*)*3);
v_assignment_427_ = lean_ctor_get(v_infoState_413_, 0);
v_lazyAssignment_428_ = lean_ctor_get(v_infoState_413_, 1);
v_isSharedCheck_441_ = !lean_is_exclusive(v_infoState_413_);
if (v_isSharedCheck_441_ == 0)
{
lean_object* v_unused_442_; 
v_unused_442_ = lean_ctor_get(v_infoState_413_, 2);
lean_dec(v_unused_442_);
v___x_430_ = v_infoState_413_;
v_isShared_431_ = v_isSharedCheck_441_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_lazyAssignment_428_);
lean_inc(v_assignment_427_);
lean_dec(v_infoState_413_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_441_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_432_; lean_object* v___x_434_; 
v___x_432_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___closed__1);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 2, v___x_432_);
v___x_434_ = v___x_430_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_assignment_427_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_lazyAssignment_428_);
lean_ctor_set(v_reuseFailAlloc_440_, 2, v___x_432_);
lean_ctor_set_uint8(v_reuseFailAlloc_440_, sizeof(void*)*3, v_enabled_426_);
v___x_434_ = v_reuseFailAlloc_440_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
lean_object* v___x_436_; 
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 8, v___x_434_);
v___x_436_ = v___x_424_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_env_414_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v_nextMacroScope_415_);
lean_ctor_set(v_reuseFailAlloc_439_, 2, v_ngen_416_);
lean_ctor_set(v_reuseFailAlloc_439_, 3, v_auxDeclNGen_417_);
lean_ctor_set(v_reuseFailAlloc_439_, 4, v_traceState_418_);
lean_ctor_set(v_reuseFailAlloc_439_, 5, v_cache_419_);
lean_ctor_set(v_reuseFailAlloc_439_, 6, v_recordedDeps_420_);
lean_ctor_set(v_reuseFailAlloc_439_, 7, v_messages_421_);
lean_ctor_set(v_reuseFailAlloc_439_, 8, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_439_, 9, v_snapshotTasks_422_);
v___x_436_ = v_reuseFailAlloc_439_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
lean_object* v___x_437_; uint8_t v_tag_438_; 
v___x_437_ = lean_st_ref_put(v___y_407_, v___x_436_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v_trees_411_, v_tag_438_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg___boxed(lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg(v___y_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_444_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg(lean_object* v_x_447_, lean_object* v_mkInfoTree_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
lean_object* v___x_458_; lean_object* v_infoState_459_; uint8_t v_enabled_460_; 
v___x_458_ = lean_st_ref_get(v___y_456_);
v_infoState_459_ = lean_ctor_get(v___x_458_, 8);
lean_inc_ref(v_infoState_459_);
lean_dec(v___x_458_);
v_enabled_460_ = lean_ctor_get_uint8(v_infoState_459_, sizeof(void*)*3);
lean_dec_ref(v_infoState_459_);
if (v_enabled_460_ == 0)
{
lean_object* v___x_461_; 
lean_dec_ref(v_mkInfoTree_448_);
lean_inc(v___y_456_);
lean_inc_ref(v___y_455_);
lean_inc(v___y_454_);
lean_inc_ref(v___y_453_);
lean_inc(v___y_452_);
lean_inc_ref(v___y_451_);
lean_inc(v___y_450_);
lean_inc_ref(v___y_449_);
v___x_461_ = lean_apply_9(v_x_447_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_461_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_461_);
lean_dec_ref(v___x_461_);
return _res;
}
else
{
lean_object* v___y_462_; uint8_t v___y_463_; lean_object* v_r_464_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg(v___y_456_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
lean_inc(v___y_456_);
lean_inc_ref(v___y_455_);
lean_inc(v___y_454_);
lean_inc_ref(v___y_453_);
lean_inc(v___y_452_);
lean_inc_ref(v___y_451_);
lean_inc(v___y_450_);
lean_inc_ref(v___y_449_);
v_r_464_ = lean_apply_9(v_x_447_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, lean_box(0));
if (lean_ptr_tag(v_r_464_) == 0)
{
lean_object* v_a_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_476_; 
v_a_465_ = lean_ctor_get(v_r_464_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v_r_464_);
if (v_isSharedCheck_476_ == 0)
{
v___x_467_ = v_r_464_;
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_a_465_);
lean_dec(v_r_464_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_470_; 
lean_inc(v_a_465_);
if (v_isShared_468_ == 0)
{
lean_ctor_set_tag(v___x_467_, 1);
v___x_470_ = v___x_467_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_465_);
v___x_470_ = v_reuseFailAlloc_475_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
lean_object* v___y_471_; uint8_t v___y_472_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0(v___y_456_, v_mkInfoTree_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_462_, v___x_470_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
lean_dec_ref(v___x_470_);
if (v___y_472_ == 0)
{
uint8_t v_tag_473_; 
lean_dec(v___y_471_);
v_tag_473_ = 0;
struct lean_results_1 _res = {v_a_465_, v_tag_473_};
return _res;
}
else
{
uint8_t v_tag_474_; 
lean_dec(v_a_465_);
v_tag_474_ = 1;
struct lean_results_1 _res = {v___y_471_, v_tag_474_};
return _res;
}
}
}
}
else
{
lean_object* v_a_477_; lean_object* v___x_478_; lean_object* v___y_479_; uint8_t v___y_480_; 
v_a_477_ = lean_ctor_get(v_r_464_, 0);
lean_inc(v_a_477_);
lean_dec_ref_known(v_r_464_, 1);
v___x_478_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___lam__0(v___y_456_, v_mkInfoTree_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_462_, v___x_478_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
if (v___y_480_ == 0)
{
uint8_t v_tag_481_; 
lean_dec(v___y_479_);
v_tag_481_ = 1;
struct lean_results_1 _res = {v_a_477_, v_tag_481_};
return _res;
}
else
{
uint8_t v_tag_482_; 
lean_dec(v_a_477_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_479_, v_tag_482_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg___boxed(lean_object* v_x_483_, lean_object* v_mkInfoTree_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_){
_start:
{
lean_object* v_res_494_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg(v_x_483_, v_mkInfoTree_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
lean_dec(v___y_492_);
lean_dec_ref(v___y_491_);
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
return v_res_494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc___lam__5(lean_object* v_steps_495_, lean_object* v___x_496_, lean_object* v___x_497_, lean_object* v_target_498_, lean_object* v_tag_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v___f_509_; lean_object* v___y_510_; uint8_t v___y_511_; 
lean_inc(v_steps_495_);
v___f_509_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__3___boxed), 14, 5);
lean_closure_set(v___f_509_, 0, v_steps_495_);
lean_closure_set(v___f_509_, 1, v_target_498_);
lean_closure_set(v___f_509_, 2, v___x_496_);
lean_closure_set(v___f_509_, 3, v_tag_499_);
lean_closure_set(v___f_509_, 4, v___x_497_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v_steps_495_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
if (v___y_511_ == 0)
{
lean_object* v___f_512_; 
v___f_512_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__4___boxed), 11, 1);
lean_closure_set(v___f_512_, 0, v___y_510_);
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg(v___f_509_, v___f_512_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
}
else
{
uint8_t v_tag_515_; 
lean_dec_ref(v___f_509_);
v_tag_515_ = 1;
struct lean_results_1 _res = {v___y_510_, v_tag_515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___lam__5___boxed(lean_object* v_steps_516_, lean_object* v___x_517_, lean_object* v___x_518_, lean_object* v_target_519_, lean_object* v_tag_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc___lam__5(v_steps_516_, v___x_517_, v___x_518_, v_target_519_, v_tag_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalCalc(lean_object* v_x_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___closed__2));
lean_inc(v_x_543_);
v___x_554_ = l_Lean_Syntax_isOfKind(v_x_543_, v___x_553_);
if (v___x_554_ == 0)
{
lean_dec(v_x_543_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg();
}
else
{
lean_object* v___x_557_; lean_object* v_steps_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v___x_557_ = lean_unsigned_to_nat(1u);
v_steps_558_ = l_Lean_Syntax_getArg(v_x_543_, v___x_557_);
v___x_559_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___closed__4));
lean_inc(v_steps_558_);
v___x_560_ = l_Lean_Syntax_isOfKind(v_steps_558_, v___x_559_);
if (v___x_560_ == 0)
{
lean_dec(v_steps_558_);
lean_dec(v_x_543_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalCalc_spec__0___redArg();
}
else
{
lean_object* v_toCold_563_; lean_object* v_currRecDepth_564_; lean_object* v_ref_565_; uint16_t v_optionFlags_566_; uint8_t v_suppressElabErrors_567_; uint8_t v_checkDeprecated_568_; uint8_t v_isRecordingDeps_569_; lean_object* v___x_570_; lean_object* v_tk_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___f_574_; uint8_t v___x_575_; lean_object* v_ref_576_; lean_object* v___x_577_; lean_object* v___y_578_; uint8_t v___y_579_; 
v_toCold_563_ = lean_ctor_get(v_a_550_, 0);
v_currRecDepth_564_ = lean_ctor_get(v_a_550_, 1);
v_ref_565_ = lean_ctor_get(v_a_550_, 2);
v_optionFlags_566_ = lean_ctor_get_uint16(v_a_550_, sizeof(void*)*3);
v_suppressElabErrors_567_ = lean_ctor_get_uint8(v_a_550_, sizeof(void*)*3 + 2);
v_checkDeprecated_568_ = lean_ctor_get_uint8(v_a_550_, sizeof(void*)*3 + 3);
v_isRecordingDeps_569_ = lean_ctor_get_uint8(v_a_550_, sizeof(void*)*3 + 4);
v___x_570_ = lean_unsigned_to_nat(0u);
v_tk_571_ = l_Lean_Syntax_getArg(v_x_543_, v___x_570_);
lean_dec(v_x_543_);
v___x_572_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___closed__5));
v___x_573_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___closed__6));
v___f_574_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___lam__5___boxed), 14, 3);
lean_closure_set(v___f_574_, 0, v_steps_558_);
lean_closure_set(v___f_574_, 1, v___x_572_);
lean_closure_set(v___f_574_, 2, v___x_573_);
v___x_575_ = 0;
v_ref_576_ = l_Lean_replaceRef(v_tk_571_, v_ref_565_);
lean_dec(v_tk_571_);
lean_inc(v_currRecDepth_564_);
lean_inc_ref(v_toCold_563_);
v___x_577_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_577_, 0, v_toCold_563_);
lean_ctor_set(v___x_577_, 1, v_currRecDepth_564_);
lean_ctor_set(v___x_577_, 2, v_ref_576_);
lean_ctor_set_uint16(v___x_577_, sizeof(void*)*3, v_optionFlags_566_);
lean_ctor_set_uint8(v___x_577_, sizeof(void*)*3 + 2, v_suppressElabErrors_567_);
lean_ctor_set_uint8(v___x_577_, sizeof(void*)*3 + 3, v_checkDeprecated_568_);
lean_ctor_set_uint8(v___x_577_, sizeof(void*)*3 + 4, v_isRecordingDeps_569_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_closeMainGoalUsing(v___x_573_, v___f_574_, v___x_575_, v_a_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_, v___x_577_, v_a_551_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
lean_dec_ref_known(v___x_577_, 3);
struct lean_results_1 _res = {v___y_578_, v___y_579_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalCalc___boxed(lean_object* v_x_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalCalc(v_x_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3(lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___redArg(v___y_598_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3___boxed(lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3_spec__3(v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3(lean_object* v_00_u03b1_612_, lean_object* v_x_613_, lean_object* v_mkInfoTree_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___redArg(v_x_613_, v_mkInfoTree_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3___boxed(lean_object* v_00_u03b1_626_, lean_object* v_x_627_, lean_object* v_mkInfoTree_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_Tactic_evalCalc_spec__3(v_00_u03b1_626_, v_x_627_, v_mkInfoTree_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1(){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_648_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_649_ = ((lean_object*)(l_Lean_Elab_Tactic_evalCalc___closed__2));
v___x_650_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3));
v___x_651_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalCalc___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_648_, v___x_649_, v___x_650_, v___x_651_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___boxed(lean_object* v_a_654_){
_start:
{
lean_object* v_res_655_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1();
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
return v_res_655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3(){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_658_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3));
v___x_659_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___closed__0));
return l_Lean_addBuiltinDocString(v___x_658_, v___x_659_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___boxed(lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3();
v_res_663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_663_, 0, _res.v0);
}
return v_res_663_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5(){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_690_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___closed__3));
v___x_691_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_690_, v___x_691_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___boxed(lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5();
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
return v_res_695_;
}
}
lean_object* runtime_initialize_Lean_Elab_Calc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Calc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_docString__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Calc_0__Lean_Elab_Tactic_evalCalc___regBuiltin_Lean_Elab_Tactic_evalCalc_declRange__5___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Calc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Calc(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Calc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Calc(builtin);
}
#ifdef __cplusplus
}
#endif
