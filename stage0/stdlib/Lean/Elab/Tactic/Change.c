// Lean compiler output
// Module: Lean.Elab.Tactic.Change
// Imports: public import Lean.Meta.Tactic.Replace public import Lean.Elab.Tactic.Location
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
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVars(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_mkOptionalNode(lean_object*);
lean_object* l_Lean_Elab_Tactic_expandOptLocation(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withLocation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainTag___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_runTermElab___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLazyM(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withCollectingNewGoalsFrom(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_changeLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "`change` tactic failed, pattern"};
static const lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "\nis not definitionally equal to target"};
static const lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChangeDefaultError___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChangeDefaultError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalChange___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "`change` tactic failed"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_evalChange___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalChange___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_evalChange___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_elabChangeDefaultError___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalChange___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalChange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_evalChange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_evalChange___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_evalChange___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "change"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__3_value),LEAN_SCALAR_PTR_LITERAL(228, 221, 63, 213, 180, 29, 27, 230)}};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalChange___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalChange___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_evalChange___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalChange___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__6_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Lean_Elab_Tactic_evalChange___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "evalChange"};
static const lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_evalChange___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(60, 128, 2, 217, 119, 234, 30, 147)}};
static const lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 757, .m_capacity = 757, .m_length = 752, .m_data = "`change` can be used to replace the main goal or its hypotheses with\ndifferent, yet definitionally equal, goal or hypotheses.\n\nFor example, if `n : Nat` and the current goal is `⊢ n + 2 = 2`, then\n```lean\nchange _ + 1 = _\n```\nchanges the goal to `⊢ n + 1 + 1 = 2`.\n\nThe tactic also applies to hypotheses. If `h : n + 2 = 2` and `h' : n + 3 = 4`\nare hypotheses, then\n```lean\nchange _ + 1 = _ at h h'\n```\nchanges their types to be `h : n + 1 + 1 = 2` and `h' : n + 2 + 1 = 4`.\n\nChange is like `refine` in that every placeholder needs to be solved for by unification,\nbut using named placeholders or `\?_` results in `change` to creating new goals.\n\nThe tactic `show e` is interchangeable with `change e`, where the pattern `e` is applied to\nthe main goal."};
static const lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__2));
v___x_6_ = l_Lean_stringToMessageData(v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChangeDefaultError___redArg(lean_object* v_p_7_, lean_object* v_tgt_8_){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; uint8_t v_tag_17_; 
v___x_10_ = lean_obj_once(&l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1, &l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__1);
v___x_11_ = l_Lean_indentExpr(v_p_7_);
v___x_12_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_10_);
lean_ctor_set(v___x_12_, 1, v___x_11_);
v___x_13_ = lean_obj_once(&l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3, &l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3_once, _init_l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___closed__3);
v___x_14_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_12_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
v___x_15_ = l_Lean_indentExpr(v_tgt_8_);
v___x_16_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_14_);
lean_ctor_set(v___x_16_, 1, v___x_15_);
v_tag_17_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___redArg___boxed(lean_object* v_p_18_, lean_object* v_tgt_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabChangeDefaultError___redArg(v_p_18_, v_tgt_19_);
v_res_21_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_21_, 0, _res.v0);
}
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChangeDefaultError(lean_object* v_p_22_, lean_object* v_tgt_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
return l_Lean_Elab_Tactic_elabChangeDefaultError___redArg(v_p_22_, v_tgt_23_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChangeDefaultError___boxed(lean_object* v_p_31_, lean_object* v_tgt_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabChangeDefaultError(v_p_31_, v_tgt_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
lean_dec(v_a_34_);
lean_dec_ref(v_a_33_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg(lean_object* v_e_39_, lean_object* v___y_40_){
_start:
{
uint8_t v___x_42_; 
v___x_42_ = l_Lean_Expr_hasMVar(v_e_39_);
if (v___x_42_ == 0)
{
uint8_t v_tag_43_; 
v_tag_43_ = 0;
struct lean_results_1 _res = {v_e_39_, v_tag_43_};
return _res;
}
else
{
lean_object* v___x_44_; lean_object* v_mctx_45_; lean_object* v___x_46_; lean_object* v_fst_47_; lean_object* v_snd_48_; lean_object* v___x_49_; lean_object* v_cache_50_; lean_object* v_zetaDeltaFVarIds_51_; lean_object* v_postponed_52_; lean_object* v_diag_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_62_; 
v___x_44_ = lean_st_ref_get(v___y_40_);
v_mctx_45_ = lean_ctor_get(v___x_44_, 0);
lean_inc_ref(v_mctx_45_);
lean_dec(v___x_44_);
v___x_46_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_39_, v_mctx_45_);
v_fst_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_fst_47_);
v_snd_48_ = lean_ctor_get(v___x_46_, 1);
lean_inc(v_snd_48_);
lean_dec_ref(v___x_46_);
v___x_49_ = lean_st_ref_take(v___y_40_);
v_cache_50_ = lean_ctor_get(v___x_49_, 1);
v_zetaDeltaFVarIds_51_ = lean_ctor_get(v___x_49_, 2);
v_postponed_52_ = lean_ctor_get(v___x_49_, 3);
v_diag_53_ = lean_ctor_get(v___x_49_, 4);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_49_);
if (v_isSharedCheck_62_ == 0)
{
lean_object* v_unused_63_; 
v_unused_63_ = lean_ctor_get(v___x_49_, 0);
lean_dec(v_unused_63_);
v___x_55_ = v___x_49_;
v_isShared_56_ = v_isSharedCheck_62_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_diag_53_);
lean_inc(v_postponed_52_);
lean_inc(v_zetaDeltaFVarIds_51_);
lean_inc(v_cache_50_);
lean_dec(v___x_49_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_62_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_58_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 0, v_snd_48_);
v___x_58_ = v___x_55_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_snd_48_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_cache_50_);
lean_ctor_set(v_reuseFailAlloc_61_, 2, v_zetaDeltaFVarIds_51_);
lean_ctor_set(v_reuseFailAlloc_61_, 3, v_postponed_52_);
lean_ctor_set(v_reuseFailAlloc_61_, 4, v_diag_53_);
v___x_58_ = v_reuseFailAlloc_61_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; uint8_t v_tag_60_; 
v___x_59_ = lean_st_ref_put(v___y_40_, v___x_58_);
v_tag_60_ = 0;
struct lean_results_1 _res = {v_fst_47_, v_tag_60_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg___boxed(lean_object* v_e_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg(v_e_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1(lean_object* v_e_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg(v_e_68_, v___y_74_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___boxed(lean_object* v_e_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1(v_e_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange___lam__0(lean_object* v_e_91_, lean_object* v_p_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v___x_100_; 
lean_inc_ref(v_e_91_);
v___x_100_ = lean_infer_type(v_e_91_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
if (lean_ptr_tag(v___x_100_) == 0)
{
lean_object* v_a_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_126_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_126_ == 0)
{
v___x_103_ = v___x_100_;
v_isShared_104_ = v_isSharedCheck_126_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_a_101_);
lean_dec(v___x_100_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_126_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
lean_ctor_set_tag(v___x_103_, 1);
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_a_101_);
v___x_106_ = v_reuseFailAlloc_125_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___y_109_; uint8_t v___y_110_; 
v___x_107_ = 1;
v___x_108_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v_p_92_, v___x_106_, v___x_107_, v___x_107_, v___x_108_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___y_109_ = _res.v0;
v___y_110_ = _res.v1;
}
if (v___y_110_ == 0)
{
lean_object* v___y_111_; uint8_t v___y_112_; 
lean_inc_ref(v_e_91_);
lean_inc(v___y_109_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_109_, v_e_91_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
uint8_t v___x_113_; 
v___x_113_ = lean_unbox(v___y_111_);
if (v___x_113_ == 0)
{
uint8_t v___x_114_; uint8_t v___x_115_; lean_object* v___y_116_; uint8_t v___y_117_; 
v___x_114_ = 2;
v___x_115_ = lean_unbox(v___y_111_);
lean_dec(v___y_111_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVars(v___x_114_, v___x_115_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___y_116_ = _res.v0;
v___y_117_ = _res.v1;
}
if (v___y_117_ == 0)
{
lean_object* v___y_118_; uint8_t v___y_119_; 
lean_dec(v___y_116_);
lean_inc(v___y_109_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_109_, v_e_91_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
uint8_t v_tag_120_; 
lean_dec(v___y_118_);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___y_109_, v_tag_120_};
return _res;
}
else
{
uint8_t v_tag_121_; 
lean_dec(v___y_109_);
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_118_, v_tag_121_};
return _res;
}
}
else
{
uint8_t v_tag_122_; 
lean_dec(v___y_109_);
lean_dec_ref(v_e_91_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_116_, v_tag_122_};
return _res;
}
}
else
{
uint8_t v_tag_123_; 
lean_dec(v___y_111_);
lean_dec_ref(v_e_91_);
v_tag_123_ = 0;
struct lean_results_1 _res = {v___y_109_, v_tag_123_};
return _res;
}
}
else
{
uint8_t v_tag_124_; 
lean_dec(v___y_109_);
lean_dec_ref(v_e_91_);
v_tag_124_ = 1;
struct lean_results_1 _res = {v___y_111_, v_tag_124_};
return _res;
}
}
else
{
lean_dec_ref(v_e_91_);
struct lean_results_1 _res = {v___y_109_, v___y_110_};
return _res;
}
}
}
}
else
{
lean_dec(v_p_92_);
lean_dec_ref(v_e_91_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_100_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_100_);
lean_dec_ref(v___x_100_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___lam__0___boxed(lean_object* v_e_127_, lean_object* v_p_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabChange___lam__0(v_e_127_, v_p_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange___lam__1(lean_object* v___x_137_, lean_object* v_a_138_, lean_object* v_e_139_, lean_object* v_mkDefeqError_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
uint8_t v_trackZetaDelta_146_; lean_object* v_zetaDeltaSet_147_; lean_object* v_lctx_148_; lean_object* v_localInstances_149_; lean_object* v_defEqCtx_x3f_150_; lean_object* v_synthPendingDepth_151_; lean_object* v_customCanUnfoldPredicate_x3f_152_; uint8_t v_univApprox_153_; uint8_t v_inTypeClassResolution_154_; uint8_t v_cacheInferType_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_170_; 
v_trackZetaDelta_146_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7);
v_zetaDeltaSet_147_ = lean_ctor_get(v___y_141_, 1);
v_lctx_148_ = lean_ctor_get(v___y_141_, 2);
v_localInstances_149_ = lean_ctor_get(v___y_141_, 3);
v_defEqCtx_x3f_150_ = lean_ctor_get(v___y_141_, 4);
v_synthPendingDepth_151_ = lean_ctor_get(v___y_141_, 5);
v_customCanUnfoldPredicate_x3f_152_ = lean_ctor_get(v___y_141_, 6);
v_univApprox_153_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_154_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 2);
v_cacheInferType_155_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 3);
v_isSharedCheck_170_ = !lean_is_exclusive(v___y_141_);
if (v_isSharedCheck_170_ == 0)
{
lean_object* v_unused_171_; 
v_unused_171_ = lean_ctor_get(v___y_141_, 0);
lean_dec(v_unused_171_);
v___x_157_ = v___y_141_;
v_isShared_158_ = v_isSharedCheck_170_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_152_);
lean_inc(v_synthPendingDepth_151_);
lean_inc(v_defEqCtx_x3f_150_);
lean_inc(v_localInstances_149_);
lean_inc(v_lctx_148_);
lean_inc(v_zetaDeltaSet_147_);
lean_dec(v___y_141_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_170_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
uint64_t v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_159_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_137_);
v___x_160_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_160_, 0, v___x_137_);
lean_ctor_set_uint64(v___x_160_, sizeof(void*)*1, v___x_159_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_160_);
v___x_162_ = v___x_157_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_zetaDeltaSet_147_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_lctx_148_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_localInstances_149_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_defEqCtx_x3f_150_);
lean_ctor_set(v_reuseFailAlloc_169_, 5, v_synthPendingDepth_151_);
lean_ctor_set(v_reuseFailAlloc_169_, 6, v_customCanUnfoldPredicate_x3f_152_);
lean_ctor_set_uint8(v_reuseFailAlloc_169_, sizeof(void*)*7, v_trackZetaDelta_146_);
lean_ctor_set_uint8(v_reuseFailAlloc_169_, sizeof(void*)*7 + 1, v_univApprox_153_);
lean_ctor_set_uint8(v_reuseFailAlloc_169_, sizeof(void*)*7 + 2, v_inTypeClassResolution_154_);
lean_ctor_set_uint8(v_reuseFailAlloc_169_, sizeof(void*)*7 + 3, v_cacheInferType_155_);
v___x_162_ = v_reuseFailAlloc_169_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___y_163_; uint8_t v___y_164_; 
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_a_138_, v_e_139_, v___x_162_, v___y_142_, v___y_143_, v___y_144_);
v___y_163_ = _res.v0;
v___y_164_ = _res.v1;
}
if (v___y_164_ == 0)
{
lean_object* v_fst_165_; lean_object* v_snd_166_; lean_object* v___x_167_; 
v_fst_165_ = lean_ctor_get(v___y_163_, 0);
lean_inc(v_fst_165_);
v_snd_166_ = lean_ctor_get(v___y_163_, 1);
lean_inc(v_snd_166_);
lean_dec(v___y_163_);
v___x_167_ = lean_apply_7(v_mkDefeqError_140_, v_fst_165_, v_snd_166_, v___x_162_, v___y_142_, v___y_143_, v___y_144_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_167_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_167_);
lean_dec_ref(v___x_167_);
return _res;
}
else
{
uint8_t v_tag_168_; 
lean_dec_ref(v___x_162_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v_mkDefeqError_140_);
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_163_, v_tag_168_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___lam__1___boxed(lean_object* v___x_172_, lean_object* v_a_173_, lean_object* v_e_174_, lean_object* v_mkDefeqError_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_){
_start:
{
lean_object* v_res_181_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabChange___lam__1(v___x_172_, v_a_173_, v_e_174_, v_mkDefeqError_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0(lean_object* v_msgData_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___x_188_; lean_object* v_env_189_; uint8_t v___x_190_; lean_object* v_env_191_; lean_object* v___x_192_; lean_object* v_toCold_193_; lean_object* v_mctx_194_; lean_object* v_lctx_195_; lean_object* v_options_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_188_ = lean_st_ref_get(v___y_186_);
v_env_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc_ref(v_env_189_);
lean_dec(v___x_188_);
v___x_190_ = 0;
v_env_191_ = l_Lean_Environment_setRecordingDeps(v_env_189_, v___x_190_);
v___x_192_ = lean_st_ref_get(v___y_184_);
v_toCold_193_ = lean_ctor_get(v___y_185_, 0);
v_mctx_194_ = lean_ctor_get(v___x_192_, 0);
lean_inc_ref(v_mctx_194_);
lean_dec(v___x_192_);
v_lctx_195_ = lean_ctor_get(v___y_183_, 2);
v_options_196_ = lean_ctor_get(v_toCold_193_, 2);
lean_inc_ref(v_options_196_);
lean_inc_ref(v_lctx_195_);
v___x_197_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_197_, 0, v_env_191_);
lean_ctor_set(v___x_197_, 1, v_mctx_194_);
lean_ctor_set(v___x_197_, 2, v_lctx_195_);
lean_ctor_set(v___x_197_, 3, v_options_196_);
v___x_198_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_msgData_182_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0___boxed(lean_object* v_msgData_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0(v_msgData_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(lean_object* v_msg_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v_ref_213_; lean_object* v___y_214_; uint8_t v___y_215_; lean_object* v___x_216_; uint8_t v_tag_217_; 
v_ref_213_ = lean_ctor_get(v___y_210_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0_spec__0(v_msg_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
lean_inc(v_ref_213_);
v___x_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_216_, 0, v_ref_213_);
lean_ctor_set(v___x_216_, 1, v___y_214_);
v_tag_217_ = 1;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg___boxed(lean_object* v_msg_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_res_224_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(v_msg_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
v_res_224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_224_, 0, _res.v0);
}
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
return v_res_224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_elabChange(lean_object* v_e_225_, lean_object* v_p_226_, lean_object* v_mkDefeqError_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v___y_238_; lean_object* v___f_241_; uint8_t v___x_242_; lean_object* v___y_243_; uint8_t v___y_244_; 
lean_inc_ref(v_e_225_);
v___f_241_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_elabChange___lam__0___boxed), 9, 2);
lean_closure_set(v___f_241_, 0, v_e_225_);
lean_closure_set(v___f_241_, 1, v_p_226_);
v___x_242_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_runTermElab___redArg(v___f_241_, v___x_242_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
lean_object* v___x_245_; uint8_t v_foApprox_246_; uint8_t v_ctxApprox_247_; uint8_t v_quasiPatternApprox_248_; uint8_t v_constApprox_249_; uint8_t v_isDefEqStuckEx_250_; uint8_t v_unificationHints_251_; uint8_t v_proofIrrelevance_252_; uint8_t v_offsetCnstrs_253_; uint8_t v_transparency_254_; uint8_t v_etaStruct_255_; uint8_t v_univApprox_256_; uint8_t v_iota_257_; uint8_t v_beta_258_; uint8_t v_proj_259_; uint8_t v_zeta_260_; uint8_t v_zetaDelta_261_; uint8_t v_zetaUnused_262_; uint8_t v_zetaHave_263_; uint8_t v_canUnfoldPredicateConfig_264_; uint8_t v_stringLitToCtor_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_301_; 
v___x_245_ = l_Lean_Meta_Context_config(v_a_232_);
v_foApprox_246_ = lean_ctor_get_uint8(v___x_245_, 0);
v_ctxApprox_247_ = lean_ctor_get_uint8(v___x_245_, 1);
v_quasiPatternApprox_248_ = lean_ctor_get_uint8(v___x_245_, 2);
v_constApprox_249_ = lean_ctor_get_uint8(v___x_245_, 3);
v_isDefEqStuckEx_250_ = lean_ctor_get_uint8(v___x_245_, 4);
v_unificationHints_251_ = lean_ctor_get_uint8(v___x_245_, 5);
v_proofIrrelevance_252_ = lean_ctor_get_uint8(v___x_245_, 6);
v_offsetCnstrs_253_ = lean_ctor_get_uint8(v___x_245_, 8);
v_transparency_254_ = lean_ctor_get_uint8(v___x_245_, 9);
v_etaStruct_255_ = lean_ctor_get_uint8(v___x_245_, 10);
v_univApprox_256_ = lean_ctor_get_uint8(v___x_245_, 11);
v_iota_257_ = lean_ctor_get_uint8(v___x_245_, 12);
v_beta_258_ = lean_ctor_get_uint8(v___x_245_, 13);
v_proj_259_ = lean_ctor_get_uint8(v___x_245_, 14);
v_zeta_260_ = lean_ctor_get_uint8(v___x_245_, 15);
v_zetaDelta_261_ = lean_ctor_get_uint8(v___x_245_, 16);
v_zetaUnused_262_ = lean_ctor_get_uint8(v___x_245_, 17);
v_zetaHave_263_ = lean_ctor_get_uint8(v___x_245_, 18);
v_canUnfoldPredicateConfig_264_ = lean_ctor_get_uint8(v___x_245_, 19);
v_stringLitToCtor_265_ = lean_ctor_get_uint8(v___x_245_, 20);
v_isSharedCheck_301_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_301_ == 0)
{
v___x_267_ = v___x_245_;
v_isShared_268_ = v_isSharedCheck_301_;
goto v_resetjp_266_;
}
else
{
lean_dec(v___x_245_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_301_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
uint8_t v_trackZetaDelta_269_; lean_object* v_zetaDeltaSet_270_; lean_object* v_lctx_271_; lean_object* v_localInstances_272_; lean_object* v_defEqCtx_x3f_273_; lean_object* v_synthPendingDepth_274_; lean_object* v_customCanUnfoldPredicate_x3f_275_; uint8_t v_univApprox_276_; uint8_t v_inTypeClassResolution_277_; uint8_t v_cacheInferType_278_; uint8_t v___x_279_; lean_object* v___x_281_; 
v_trackZetaDelta_269_ = lean_ctor_get_uint8(v_a_232_, sizeof(void*)*7);
v_zetaDeltaSet_270_ = lean_ctor_get(v_a_232_, 1);
v_lctx_271_ = lean_ctor_get(v_a_232_, 2);
v_localInstances_272_ = lean_ctor_get(v_a_232_, 3);
v_defEqCtx_x3f_273_ = lean_ctor_get(v_a_232_, 4);
v_synthPendingDepth_274_ = lean_ctor_get(v_a_232_, 5);
v_customCanUnfoldPredicate_x3f_275_ = lean_ctor_get(v_a_232_, 6);
v_univApprox_276_ = lean_ctor_get_uint8(v_a_232_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_277_ = lean_ctor_get_uint8(v_a_232_, sizeof(void*)*7 + 2);
v_cacheInferType_278_ = lean_ctor_get_uint8(v_a_232_, sizeof(void*)*7 + 3);
v___x_279_ = 1;
if (v_isShared_268_ == 0)
{
v___x_281_ = v___x_267_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 0, v_foApprox_246_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 1, v_ctxApprox_247_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 2, v_quasiPatternApprox_248_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 3, v_constApprox_249_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 4, v_isDefEqStuckEx_250_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 5, v_unificationHints_251_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 6, v_proofIrrelevance_252_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 8, v_offsetCnstrs_253_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 9, v_transparency_254_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 10, v_etaStruct_255_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 11, v_univApprox_256_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 12, v_iota_257_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 13, v_beta_258_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 14, v_proj_259_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 15, v_zeta_260_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 16, v_zetaDelta_261_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 17, v_zetaUnused_262_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 18, v_zetaHave_263_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 19, v_canUnfoldPredicateConfig_264_);
lean_ctor_set_uint8(v_reuseFailAlloc_300_, 20, v_stringLitToCtor_265_);
v___x_281_ = v_reuseFailAlloc_300_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
uint64_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
lean_ctor_set_uint8(v___x_281_, 7, v___x_279_);
v___x_282_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_281_);
v___x_283_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_283_, 0, v___x_281_);
lean_ctor_set_uint64(v___x_283_, sizeof(void*)*1, v___x_282_);
lean_inc(v_customCanUnfoldPredicate_x3f_275_);
lean_inc(v_synthPendingDepth_274_);
lean_inc(v_defEqCtx_x3f_273_);
lean_inc_ref(v_localInstances_272_);
lean_inc_ref(v_lctx_271_);
lean_inc(v_zetaDeltaSet_270_);
v___x_284_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_284_, 0, v___x_283_);
lean_ctor_set(v___x_284_, 1, v_zetaDeltaSet_270_);
lean_ctor_set(v___x_284_, 2, v_lctx_271_);
lean_ctor_set(v___x_284_, 3, v_localInstances_272_);
lean_ctor_set(v___x_284_, 4, v_defEqCtx_x3f_273_);
lean_ctor_set(v___x_284_, 5, v_synthPendingDepth_274_);
lean_ctor_set(v___x_284_, 6, v_customCanUnfoldPredicate_x3f_275_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*7, v_trackZetaDelta_269_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*7 + 1, v_univApprox_276_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*7 + 2, v_inTypeClassResolution_277_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*7 + 3, v_cacheInferType_278_);
lean_inc_ref(v_e_225_);
lean_inc(v___y_243_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_243_, v_e_225_, v___x_284_, v_a_233_, v_a_234_, v_a_235_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = lean_unbox(v___y_285_);
lean_dec(v___y_285_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___f_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; uint8_t v_tag_297_; 
v___x_288_ = l_Lean_Meta_Context_config(v___x_284_);
lean_inc_ref(v_e_225_);
lean_inc(v___y_243_);
v___f_289_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_elabChange___lam__1___boxed), 9, 4);
lean_closure_set(v___f_289_, 0, v___x_288_);
lean_closure_set(v___f_289_, 1, v___y_243_);
lean_closure_set(v___f_289_, 2, v_e_225_);
lean_closure_set(v___f_289_, 3, v_mkDefeqError_227_);
v___x_290_ = lean_unsigned_to_nat(2u);
v___x_291_ = lean_mk_empty_array_with_capacity(v___x_290_);
v___x_292_ = lean_array_push(v___x_291_, v___y_243_);
v___x_293_ = lean_array_push(v___x_292_, v_e_225_);
v___x_294_ = l_Lean_MessageData_ofLazyM(v___f_289_, v___x_293_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(v___x_294_, v___x_284_, v_a_233_, v_a_234_, v_a_235_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
lean_dec_ref_known(v___x_284_, 7);
v_tag_297_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_297_};
return _res;
}
else
{
lean_object* v___x_298_; 
lean_dec_ref_known(v___x_284_, 7);
lean_dec_ref(v_mkDefeqError_227_);
lean_dec_ref(v_e_225_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_elabChange_spec__1___redArg(v___y_243_, v_a_233_);
v___x_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_298_, 0, _res.v0);
}
v___y_238_ = v___x_298_;
goto v___jp_237_;
}
}
else
{
uint8_t v_tag_299_; 
lean_dec_ref_known(v___x_284_, 7);
lean_dec(v___y_243_);
lean_dec_ref(v_mkDefeqError_227_);
lean_dec_ref(v_e_225_);
v_tag_299_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_299_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_mkDefeqError_227_);
lean_dec_ref(v_e_225_);
struct lean_results_1 _res = {v___y_243_, v___y_244_};
return _res;
}
v___jp_237_:
{
lean_object* v_a_239_; uint8_t v_tag_240_; 
v_a_239_ = lean_ctor_get(v___y_238_, 0);
lean_inc(v_a_239_);
lean_dec_ref(v___y_238_);
v_tag_240_ = 0;
struct lean_results_1 _res = {v_a_239_, v_tag_240_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_elabChange___boxed(lean_object* v_e_302_, lean_object* v_p_303_, lean_object* v_mkDefeqError_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabChange(v_e_302_, v_p_303_, v_mkDefeqError_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0(lean_object* v_00_u03b1_315_, lean_object* v_msg_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(v_msg_316_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___boxed(lean_object* v_00_u03b1_328_, lean_object* v_msg_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0(v_00_u03b1_328_, v_msg_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_339_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_340_ = lean_box(0);
v___x_341_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
lean_ctor_set(v___x_342_, 1, v___x_340_);
return v___x_342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg(){
_start:
{
lean_object* v___x_344_; uint8_t v_tag_345_; 
v___x_344_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___closed__0);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___x_344_, v_tag_345_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg___boxed(lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0(lean_object* v_00_u03b1_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___boxed(lean_object* v_00_u03b1_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0(v_00_u03b1_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
return v_res_370_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalChange___lam__0___closed__1(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___lam__0___closed__0));
v___x_373_ = l_Lean_stringToMessageData(v___x_372_);
return v___x_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__0(lean_object* v_x_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = lean_obj_once(&l_Lean_Elab_Tactic_evalChange___lam__0___closed__1, &l_Lean_Elab_Tactic_evalChange___lam__0___closed__1_once, _init_l_Lean_Elab_Tactic_evalChange___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_elabChange_spec__0___redArg(v___x_384_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__0___boxed(lean_object* v_x_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
lean_object* v_res_397_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange___lam__0(v_x_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_);
v_res_397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_397_, 0, _res.v0);
}
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v_x_387_);
return v_res_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__1(lean_object* v_h_398_, lean_object* v_fst_399_, uint8_t v___x_400_, lean_object* v_snd_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v___y_411_; uint8_t v___y_412_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_403_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_object* v___y_413_; uint8_t v___y_414_; 
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl(v___y_411_, v_h_398_, v_fst_399_, v___x_400_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
if (v___y_414_ == 0)
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v___y_413_);
lean_ctor_set(v___x_415_, 1, v_snd_401_);
v___x_416_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_415_, v___y_403_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
uint8_t v_tag_419_; 
lean_dec(v___y_417_);
v_tag_419_ = 0;
struct lean_results_1 _res = {v___x_416_, v_tag_419_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
}
else
{
uint8_t v_tag_420_; 
lean_dec(v_snd_401_);
v_tag_420_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_420_};
return _res;
}
}
else
{
uint8_t v_tag_421_; 
lean_dec(v_snd_401_);
lean_dec_ref(v_fst_399_);
lean_dec(v_h_398_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_411_, v_tag_421_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__1___boxed(lean_object* v_h_422_, lean_object* v_fst_423_, lean_object* v___x_424_, lean_object* v_snd_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
uint8_t v___x_2424__boxed_435_; lean_object* v_res_436_; 
v___x_2424__boxed_435_ = lean_unbox(v___x_424_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange___lam__1(v_h_422_, v_fst_423_, v___x_2424__boxed_435_, v_snd_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__2(lean_object* v_newType_438_, lean_object* v___x_439_, uint8_t v___x_440_, lean_object* v_h_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v___y_451_; uint8_t v___y_452_; 
lean_inc(v_h_441_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_h_441_, v___y_446_, v___y_448_, v___y_449_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v___y_453_; uint8_t v___y_454_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainTag___redArg(v___y_443_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
v___x_455_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___lam__2___closed__0));
v___x_456_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_elabChange___boxed), 12, 3);
lean_closure_set(v___x_456_, 0, v___y_451_);
lean_closure_set(v___x_456_, 1, v_newType_438_);
lean_closure_set(v___x_456_, 2, v___x_455_);
v___x_457_ = l_Lean_Name_mkStr1(v___x_439_);
v___x_458_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withCollectingNewGoalsFrom(v___x_456_, v___y_453_, v___x_457_, v___x_458_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v_fst_461_; lean_object* v_snd_462_; lean_object* v___x_463_; lean_object* v___f_464_; 
v_fst_461_ = lean_ctor_get(v___y_459_, 0);
lean_inc(v_fst_461_);
v_snd_462_ = lean_ctor_get(v___y_459_, 1);
lean_inc(v_snd_462_);
lean_dec(v___y_459_);
v___x_463_ = lean_box(v___x_440_);
v___f_464_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalChange___lam__1___boxed), 13, 4);
lean_closure_set(v___f_464_, 0, v_h_441_);
lean_closure_set(v___f_464_, 1, v_fst_461_);
lean_closure_set(v___f_464_, 2, v___x_463_);
lean_closure_set(v___f_464_, 3, v_snd_462_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_464_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
}
else
{
uint8_t v_tag_467_; 
lean_dec(v_h_441_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___y_459_, v_tag_467_};
return _res;
}
}
else
{
uint8_t v_tag_468_; 
lean_dec(v___y_451_);
lean_dec(v_h_441_);
lean_dec_ref(v___x_439_);
lean_dec(v_newType_438_);
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_468_};
return _res;
}
}
else
{
uint8_t v_tag_469_; 
lean_dec(v_h_441_);
lean_dec_ref(v___x_439_);
lean_dec(v_newType_438_);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__2___boxed(lean_object* v_newType_470_, lean_object* v___x_471_, lean_object* v___x_472_, lean_object* v_h_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
uint8_t v___x_2495__boxed_483_; lean_object* v_res_484_; 
v___x_2495__boxed_483_ = lean_unbox(v___x_472_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange___lam__2(v_newType_470_, v___x_471_, v___x_2495__boxed_483_, v_h_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__3(lean_object* v_fst_485_, lean_object* v_snd_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
lean_object* v___y_496_; uint8_t v___y_497_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_488_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
lean_object* v___y_498_; uint8_t v___y_499_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v___y_496_, v_fst_485_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___y_498_);
lean_ctor_set(v___x_500_, 1, v_snd_486_);
v___x_501_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_500_, v___y_488_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
uint8_t v_tag_504_; 
lean_dec(v___y_502_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_501_, v_tag_504_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_502_, v___y_503_};
return _res;
}
}
else
{
uint8_t v_tag_505_; 
lean_dec(v_snd_486_);
v_tag_505_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_505_};
return _res;
}
}
else
{
uint8_t v_tag_506_; 
lean_dec(v_snd_486_);
lean_dec_ref(v_fst_485_);
v_tag_506_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__3___boxed(lean_object* v_fst_507_, lean_object* v_snd_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_){
_start:
{
lean_object* v_res_518_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange___lam__3(v_fst_507_, v_snd_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange___lam__4(lean_object* v_newType_519_, lean_object* v___x_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_){
_start:
{
lean_object* v___y_530_; uint8_t v___y_531_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainTarget(v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
lean_object* v___y_532_; uint8_t v___y_533_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainTag___redArg(v___y_522_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
v___y_532_ = _res.v0;
v___y_533_ = _res.v1;
}
if (v___y_533_ == 0)
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; lean_object* v___y_538_; uint8_t v___y_539_; 
v___x_534_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___lam__2___closed__0));
v___x_535_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_elabChange___boxed), 12, 3);
lean_closure_set(v___x_535_, 0, v___y_530_);
lean_closure_set(v___x_535_, 1, v_newType_519_);
lean_closure_set(v___x_535_, 2, v___x_534_);
v___x_536_ = l_Lean_Name_mkStr1(v___x_520_);
v___x_537_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withCollectingNewGoalsFrom(v___x_535_, v___y_532_, v___x_536_, v___x_537_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
v___y_538_ = _res.v0;
v___y_539_ = _res.v1;
}
if (v___y_539_ == 0)
{
lean_object* v_fst_540_; lean_object* v_snd_541_; lean_object* v___f_542_; 
v_fst_540_ = lean_ctor_get(v___y_538_, 0);
lean_inc(v_fst_540_);
v_snd_541_ = lean_ctor_get(v___y_538_, 1);
lean_inc(v_snd_541_);
lean_dec(v___y_538_);
v___f_542_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalChange___lam__3___boxed), 11, 2);
lean_closure_set(v___f_542_, 0, v_fst_540_);
lean_closure_set(v___f_542_, 1, v_snd_541_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_542_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
}
else
{
uint8_t v_tag_545_; 
v_tag_545_ = 1;
struct lean_results_1 _res = {v___y_538_, v_tag_545_};
return _res;
}
}
else
{
uint8_t v_tag_546_; 
lean_dec(v___y_530_);
lean_dec_ref(v___x_520_);
lean_dec(v_newType_519_);
v_tag_546_ = 1;
struct lean_results_1 _res = {v___y_532_, v_tag_546_};
return _res;
}
}
else
{
uint8_t v_tag_547_; 
lean_dec_ref(v___x_520_);
lean_dec(v_newType_519_);
v_tag_547_ = 1;
struct lean_results_1 _res = {v___y_530_, v_tag_547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___lam__4___boxed(lean_object* v_newType_548_, lean_object* v___x_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange___lam__4(v_newType_548_, v___x_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalChange(lean_object* v_x_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_586_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___closed__3));
v___x_587_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___closed__4));
lean_inc(v_x_576_);
v___x_588_ = l_Lean_Syntax_isOfKind(v_x_576_, v___x_587_);
if (v___x_588_ == 0)
{
lean_dec(v_x_576_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
}
else
{
lean_object* v___f_591_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___x_608_; lean_object* v_newType_609_; lean_object* v___x_610_; lean_object* v___f_611_; lean_object* v___f_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v___f_591_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___closed__5));
v___x_608_ = lean_unsigned_to_nat(1u);
v_newType_609_ = l_Lean_Syntax_getArg(v_x_576_, v___x_608_);
v___x_610_ = lean_box(v___x_588_);
lean_inc(v_newType_609_);
v___f_611_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalChange___lam__2___boxed), 13, 3);
lean_closure_set(v___f_611_, 0, v_newType_609_);
lean_closure_set(v___f_611_, 1, v___x_586_);
lean_closure_set(v___f_611_, 2, v___x_610_);
v___f_612_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalChange___lam__4___boxed), 11, 2);
lean_closure_set(v___f_612_, 0, v_newType_609_);
lean_closure_set(v___f_612_, 1, v___x_586_);
v___x_613_ = lean_unsigned_to_nat(2u);
v___x_614_ = l_Lean_Syntax_getArg(v_x_576_, v___x_613_);
lean_dec(v_x_576_);
v___x_615_ = l_Lean_Syntax_isNone(v___x_614_);
if (v___x_615_ == 0)
{
uint8_t v___x_616_; 
lean_inc(v___x_614_);
v___x_616_ = l_Lean_Syntax_matchesNull(v___x_614_, v___x_608_);
if (v___x_616_ == 0)
{
lean_dec(v___x_614_);
lean_dec_ref(v___f_612_);
lean_dec_ref(v___f_611_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
}
else
{
lean_object* v___x_619_; lean_object* v_loc_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_619_ = lean_unsigned_to_nat(0u);
v_loc_620_ = l_Lean_Syntax_getArg(v___x_614_, v___x_619_);
lean_dec(v___x_614_);
v___x_621_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___closed__7));
lean_inc(v_loc_620_);
v___x_622_ = l_Lean_Syntax_isOfKind(v_loc_620_, v___x_621_);
if (v___x_622_ == 0)
{
lean_dec(v_loc_620_);
lean_dec_ref(v___f_612_);
lean_dec_ref(v___f_611_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalChange_spec__0___redArg();
}
else
{
lean_object* v___x_625_; 
v___x_625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_625_, 0, v_loc_620_);
v___y_593_ = v_a_582_;
v___y_594_ = v_a_580_;
v___y_595_ = v_a_583_;
v___y_596_ = v_a_577_;
v___y_597_ = v_a_584_;
v___y_598_ = v_a_579_;
v___y_599_ = v___f_611_;
v___y_600_ = v_a_581_;
v___y_601_ = v___f_612_;
v___y_602_ = v_a_578_;
v___y_603_ = v___x_625_;
goto v___jp_592_;
}
}
}
else
{
lean_object* v___x_626_; 
lean_dec(v___x_614_);
v___x_626_ = lean_box(0);
v___y_593_ = v_a_582_;
v___y_594_ = v_a_580_;
v___y_595_ = v_a_583_;
v___y_596_ = v_a_577_;
v___y_597_ = v_a_584_;
v___y_598_ = v_a_579_;
v___y_599_ = v___f_611_;
v___y_600_ = v_a_581_;
v___y_601_ = v___f_612_;
v___y_602_ = v_a_578_;
v___y_603_ = v___x_626_;
goto v___jp_592_;
}
v___jp_592_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v___x_604_ = l_Lean_mkOptionalNode(v___y_603_);
v___x_605_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_604_);
lean_dec(v___x_604_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withLocation(v___x_605_, v___y_599_, v___y_601_, v___f_591_, v___y_596_, v___y_602_, v___y_598_, v___y_594_, v___y_600_, v___y_593_, v___y_595_, v___y_597_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
lean_dec(v___x_605_);
struct lean_results_1 _res = {v___y_606_, v___y_607_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalChange___boxed(lean_object* v_x_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_res_637_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalChange(v_x_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_);
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
lean_dec(v_a_633_);
lean_dec_ref(v_a_632_);
lean_dec(v_a_631_);
lean_dec_ref(v_a_630_);
lean_dec(v_a_629_);
lean_dec_ref(v_a_628_);
return v_res_637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1(){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_646_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_647_ = ((lean_object*)(l_Lean_Elab_Tactic_evalChange___closed__4));
v___x_648_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2));
v___x_649_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalChange___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_646_, v___x_647_, v___x_648_, v___x_649_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___boxed(lean_object* v_a_652_){
_start:
{
lean_object* v_res_653_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1();
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
return v_res_653_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3(){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___closed__2));
v___x_657_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___closed__0));
return l_Lean_addBuiltinDocString(v___x_656_, v___x_657_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___boxed(lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3();
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
return v_res_661_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Change(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Change_0__Lean_Elab_Tactic_evalChange___regBuiltin_Lean_Elab_Tactic_evalChange_docString__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Change(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Change(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Change(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Change(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Change(builtin);
}
#ifdef __cplusplus
}
#endif
