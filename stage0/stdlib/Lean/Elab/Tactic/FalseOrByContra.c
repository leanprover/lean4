// Lean compiler output
// Module: Lean.Elab.Tactic.FalseOrByContra
// Imports: public import Lean.Elab.Tactic.Basic public import Lean.Meta.Tactic.Apply public import Lean.Meta.Tactic.Intro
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_applyConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_MVarId_falseOrByContra_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__0 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__0_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__1 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__2_value_aux_0),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 114, 54, 50, 40, 156, 62, 47)}};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__2 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__3 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__3_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Elab.Tactic.FalseOrByContra"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__4 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__4_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.MVarId.falseOrByContra"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__5 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__5_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "expected at most one subgoal"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__6 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_falseOrByContra___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_falseOrByContra___closed__7;
static lean_once_cell_t l_Lean_MVarId_falseOrByContra___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_falseOrByContra___closed__8;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__9 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__9_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "byContradiction"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__10 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__10_value;
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__9_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__11_value_aux_0),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__10_value),LEAN_SCALAR_PTR_LITERAL(92, 114, 13, 107, 214, 89, 53, 175)}};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__11 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__11_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__12 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__12_value;
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__12_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_MVarId_falseOrByContra___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__13_value_aux_0),((lean_object*)&l_Lean_MVarId_falseOrByContra___closed__10_value),LEAN_SCALAR_PTR_LITERAL(143, 54, 188, 55, 95, 58, 91, 50)}};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__13 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__13_value;
static const lean_string_object l_Lean_MVarId_falseOrByContra___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_MVarId_falseOrByContra___closed__14 = (const lean_object*)&l_Lean_MVarId_falseOrByContra___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_falseOrByContra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_falseOrByContra___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_elabFalseOrByContra___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_elabFalseOrByContra___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_elabFalseOrByContra___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__0 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__0_value;
static const lean_string_object l_Lean_MVarId_elabFalseOrByContra___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__1 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__1_value;
static const lean_string_object l_Lean_MVarId_elabFalseOrByContra___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__2 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__2_value;
static const lean_string_object l_Lean_MVarId_elabFalseOrByContra___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "falseOrByContra"};
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__3 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_0),((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_1),((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_MVarId_elabFalseOrByContra___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__4_value_aux_2),((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 186, 236, 85, 98, 241, 184, 126)}};
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__4 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__4_value;
static const lean_closure_object l_Lean_MVarId_elabFalseOrByContra___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_elabFalseOrByContra___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_elabFalseOrByContra___closed__5 = (const lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_elabFalseOrByContra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_elabFalseOrByContra___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "MVarId"};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "elabFalseOrByContra"};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_elabFalseOrByContra___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 186, 234, 138, 172, 166, 87, 74)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 121, 168, 236, 1, 165, 84, 207)}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(62) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(64) << 1) | 1)),((lean_object*)(((size_t)(52) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__1_value),((lean_object*)(((size_t)(52) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(62) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(62) << 1) | 1)),((lean_object*)(((size_t)(23) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__4_value),((lean_object*)(((size_t)(23) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_MVarId_falseOrByContra_spec__0(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___f_8_; lean_object* v___x_4587__overap_9_; lean_object* v___x_10_; 
v___f_8_ = ((lean_object*)(l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___closed__0));
v___x_4587__overap_9_ = lean_panic_fn_borrowed(v___f_8_, v_msg_2_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_10_ = lean_apply_5(v___x_4587__overap_9_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_10_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_10_);
lean_dec_ref(v___x_10_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_MVarId_falseOrByContra_spec__0___boxed(lean_object* v_msg_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_MVarId_falseOrByContra_spec__0(v_msg_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
lean_dec(v___y_13_);
lean_dec_ref(v___y_12_);
return v_res_17_;
}
}
static lean_object* _init_l_Lean_MVarId_falseOrByContra___closed__7(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_30_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__6));
v___x_31_ = lean_unsigned_to_nat(13u);
v___x_32_ = lean_unsigned_to_nat(66u);
v___x_33_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__5));
v___x_34_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__4));
v___x_35_ = l_mkPanicMessageWithDecl(v___x_34_, v___x_33_, v___x_32_, v___x_31_, v___x_30_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_MVarId_falseOrByContra___closed__8(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_36_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__6));
v___x_37_ = lean_unsigned_to_nat(16u);
v___x_38_ = lean_unsigned_to_nat(61u);
v___x_39_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__5));
v___x_40_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__4));
v___x_41_ = l_mkPanicMessageWithDecl(v___x_40_, v___x_39_, v___x_38_, v___x_37_, v___x_36_);
return v___x_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_falseOrByContra(lean_object* v_g_52_, lean_object* v_useClassical_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v___y_63_; lean_object* v___y_64_; lean_object* v___y_65_; lean_object* v___y_66_; lean_object* v_val_80_; lean_object* v___y_81_; lean_object* v___y_82_; lean_object* v___y_83_; lean_object* v___y_84_; lean_object* v___y_98_; lean_object* v___y_106_; lean_object* v___y_113_; uint8_t v___y_114_; 
lean_inc(v_g_52_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_52_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
if (v___y_114_ == 0)
{
lean_object* v___y_115_; uint8_t v___y_116_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v___y_113_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v___y_115_ = _res.v0;
v___y_116_ = _res.v1;
}
if (v___y_116_ == 0)
{
lean_object* v___y_118_; lean_object* v___y_119_; lean_object* v___y_120_; lean_object* v___y_121_; 
switch(lean_obj_tag(v___y_115_))
{
case 4:
{
lean_object* v_declName_165_; 
v_declName_165_ = lean_ctor_get(v___y_115_, 0);
if (lean_obj_tag(v_declName_165_) == 1)
{
lean_object* v_pre_166_; 
v_pre_166_ = lean_ctor_get(v_declName_165_, 0);
if (lean_obj_tag(v_pre_166_) == 0)
{
lean_object* v_str_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v_str_167_ = lean_ctor_get(v_declName_165_, 1);
v___x_168_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__0));
v___x_169_ = lean_string_dec_eq(v_str_167_, v___x_168_);
if (v___x_169_ == 0)
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
else
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
lean_dec_ref_known(v___y_115_, 2);
v___x_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_170_, 0, v_g_52_);
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
}
else
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
else
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
case 7:
{
lean_object* v___x_172_; uint8_t v_transparency_173_; uint8_t v___x_174_; uint8_t v___x_175_; 
lean_dec_ref_known(v___y_115_, 3);
v___x_172_ = l_Lean_Meta_Context_config(v_a_54_);
v_transparency_173_ = lean_ctor_get_uint8(v___x_172_, 9);
lean_dec_ref(v___x_172_);
v___x_174_ = 0;
v___x_175_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_173_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v_keyedConfig_176_; uint8_t v_trackZetaDelta_177_; lean_object* v_zetaDeltaSet_178_; lean_object* v_lctx_179_; lean_object* v_localInstances_180_; lean_object* v_defEqCtx_x3f_181_; lean_object* v_synthPendingDepth_182_; lean_object* v_customCanUnfoldPredicate_x3f_183_; uint8_t v_univApprox_184_; uint8_t v_inTypeClassResolution_185_; uint8_t v_cacheInferType_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; lean_object* v___x_190_; 
v_keyedConfig_176_ = lean_ctor_get(v_a_54_, 0);
v_trackZetaDelta_177_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7);
v_zetaDeltaSet_178_ = lean_ctor_get(v_a_54_, 1);
v_lctx_179_ = lean_ctor_get(v_a_54_, 2);
v_localInstances_180_ = lean_ctor_get(v_a_54_, 3);
v_defEqCtx_x3f_181_ = lean_ctor_get(v_a_54_, 4);
v_synthPendingDepth_182_ = lean_ctor_get(v_a_54_, 5);
v_customCanUnfoldPredicate_x3f_183_ = lean_ctor_get(v_a_54_, 6);
v_univApprox_184_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_185_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 2);
v_cacheInferType_186_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_176_);
v___x_187_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_174_, v_keyedConfig_176_);
lean_inc(v_customCanUnfoldPredicate_x3f_183_);
lean_inc(v_synthPendingDepth_182_);
lean_inc(v_defEqCtx_x3f_181_);
lean_inc_ref(v_localInstances_180_);
lean_inc_ref(v_lctx_179_);
lean_inc(v_zetaDeltaSet_178_);
v___x_188_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_188_, 0, v___x_187_);
lean_ctor_set(v___x_188_, 1, v_zetaDeltaSet_178_);
lean_ctor_set(v___x_188_, 2, v_lctx_179_);
lean_ctor_set(v___x_188_, 3, v_localInstances_180_);
lean_ctor_set(v___x_188_, 4, v_defEqCtx_x3f_181_);
lean_ctor_set(v___x_188_, 5, v_synthPendingDepth_182_);
lean_ctor_set(v___x_188_, 6, v_customCanUnfoldPredicate_x3f_183_);
lean_ctor_set_uint8(v___x_188_, sizeof(void*)*7, v_trackZetaDelta_177_);
lean_ctor_set_uint8(v___x_188_, sizeof(void*)*7 + 1, v_univApprox_184_);
lean_ctor_set_uint8(v___x_188_, sizeof(void*)*7 + 2, v_inTypeClassResolution_185_);
lean_ctor_set_uint8(v___x_188_, sizeof(void*)*7 + 3, v_cacheInferType_186_);
v___x_189_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_52_, v___x_189_, v___x_188_, v_a_55_, v_a_56_, v_a_57_);
v___x_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_190_, 0, _res.v0);
}
lean_dec_ref_known(v___x_188_, 7);
v___y_98_ = v___x_190_;
goto v___jp_97_;
}
else
{
lean_object* v___x_191_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_52_, v___x_175_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v___x_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_191_, 0, _res.v0);
}
v___y_98_ = v___x_191_;
goto v___jp_97_;
}
}
case 5:
{
lean_object* v_fn_192_; 
v_fn_192_ = lean_ctor_get(v___y_115_, 0);
if (lean_ptr_tag(v_fn_192_) == 4)
{
lean_object* v_declName_193_; 
v_declName_193_ = lean_ctor_get(v_fn_192_, 0);
if (lean_obj_tag(v_declName_193_) == 1)
{
lean_object* v_pre_194_; 
v_pre_194_ = lean_ctor_get(v_declName_193_, 0);
if (lean_obj_tag(v_pre_194_) == 0)
{
lean_object* v_str_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_str_195_ = lean_ctor_get(v_declName_193_, 1);
v___x_196_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__14));
v___x_197_ = lean_string_dec_eq(v_str_195_, v___x_196_);
if (v___x_197_ == 0)
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
else
{
lean_object* v___x_198_; uint8_t v_transparency_199_; uint8_t v___x_200_; uint8_t v___x_201_; 
lean_dec_ref_known(v___y_115_, 2);
v___x_198_ = l_Lean_Meta_Context_config(v_a_54_);
v_transparency_199_ = lean_ctor_get_uint8(v___x_198_, 9);
lean_dec_ref(v___x_198_);
v___x_200_ = 0;
v___x_201_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_199_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v_keyedConfig_202_; uint8_t v_trackZetaDelta_203_; lean_object* v_zetaDeltaSet_204_; lean_object* v_lctx_205_; lean_object* v_localInstances_206_; lean_object* v_defEqCtx_x3f_207_; lean_object* v_synthPendingDepth_208_; lean_object* v_customCanUnfoldPredicate_x3f_209_; uint8_t v_univApprox_210_; uint8_t v_inTypeClassResolution_211_; uint8_t v_cacheInferType_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v_keyedConfig_202_ = lean_ctor_get(v_a_54_, 0);
v_trackZetaDelta_203_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7);
v_zetaDeltaSet_204_ = lean_ctor_get(v_a_54_, 1);
v_lctx_205_ = lean_ctor_get(v_a_54_, 2);
v_localInstances_206_ = lean_ctor_get(v_a_54_, 3);
v_defEqCtx_x3f_207_ = lean_ctor_get(v_a_54_, 4);
v_synthPendingDepth_208_ = lean_ctor_get(v_a_54_, 5);
v_customCanUnfoldPredicate_x3f_209_ = lean_ctor_get(v_a_54_, 6);
v_univApprox_210_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_211_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 2);
v_cacheInferType_212_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_202_);
v___x_213_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_200_, v_keyedConfig_202_);
lean_inc(v_customCanUnfoldPredicate_x3f_209_);
lean_inc(v_synthPendingDepth_208_);
lean_inc(v_defEqCtx_x3f_207_);
lean_inc_ref(v_localInstances_206_);
lean_inc_ref(v_lctx_205_);
lean_inc(v_zetaDeltaSet_204_);
v___x_214_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v_zetaDeltaSet_204_);
lean_ctor_set(v___x_214_, 2, v_lctx_205_);
lean_ctor_set(v___x_214_, 3, v_localInstances_206_);
lean_ctor_set(v___x_214_, 4, v_defEqCtx_x3f_207_);
lean_ctor_set(v___x_214_, 5, v_synthPendingDepth_208_);
lean_ctor_set(v___x_214_, 6, v_customCanUnfoldPredicate_x3f_209_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*7, v_trackZetaDelta_203_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*7 + 1, v_univApprox_210_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*7 + 2, v_inTypeClassResolution_211_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*7 + 3, v_cacheInferType_212_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_52_, v___x_197_, v___x_214_, v_a_55_, v_a_56_, v_a_57_);
v___x_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_215_, 0, _res.v0);
}
lean_dec_ref_known(v___x_214_, 7);
v___y_106_ = v___x_215_;
goto v___jp_105_;
}
else
{
lean_object* v___x_216_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_52_, v___x_201_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v___x_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_216_, 0, _res.v0);
}
v___y_106_ = v___x_216_;
goto v___jp_105_;
}
}
}
else
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
else
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
else
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
default: 
{
v___y_118_ = v_a_54_;
v___y_119_ = v_a_55_;
v___y_120_ = v_a_56_;
v___y_121_ = v_a_57_;
goto v___jp_117_;
}
}
v___jp_117_:
{
lean_object* v___y_122_; uint8_t v___y_123_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_115_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_122_ = _res.v0;
v___y_123_ = _res.v1;
}
if (v___y_123_ == 0)
{
uint8_t v___x_124_; 
v___x_124_ = lean_unbox(v___y_122_);
if (v___x_124_ == 0)
{
lean_dec(v___y_122_);
v___y_63_ = v___y_118_;
v___y_64_ = v___y_119_;
v___y_65_ = v___y_120_;
v___y_66_ = v___y_121_;
goto v___jp_62_;
}
else
{
if (!lean_is_scalar(v_useClassical_53_))
{
lean_object* v_val_141_; uint8_t v___x_142_; 
v_val_141_ = lean_ctor_get(v_useClassical_53_, 0);
v___x_142_ = lean_unbox(v_val_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; uint8_t v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; uint8_t v___x_147_; uint8_t v___x_148_; lean_object* v___y_149_; uint8_t v___y_150_; 
v___x_143_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__11));
v___x_144_ = 0;
v___x_145_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_145_, 0, v___x_144_);
v___x_146_ = lean_unbox(v___y_122_);
lean_ctor_set_uint8(v___x_145_, 1, v___x_146_);
v___x_147_ = lean_unbox(v_val_141_);
lean_ctor_set_uint8(v___x_145_, 2, v___x_147_);
v___x_148_ = lean_unbox(v___y_122_);
lean_dec(v___y_122_);
lean_ctor_set_uint8(v___x_145_, 3, v___x_148_);
lean_inc(v_g_52_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_g_52_, v___x_143_, v___x_145_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_dec(v_g_52_);
v_val_80_ = v___y_149_;
v___y_81_ = v___y_118_;
v___y_82_ = v___y_119_;
v___y_83_ = v___y_120_;
v___y_84_ = v___y_121_;
goto v___jp_79_;
}
else
{
uint8_t v___x_151_; 
v___x_151_ = l_Lean_Exception_isInterrupt(v___y_149_);
if (v___x_151_ == 0)
{
uint8_t v___x_152_; 
lean_inc(v___y_149_);
v___x_152_ = l_Lean_Exception_isRuntime(v___y_149_);
if (v___x_152_ == 0)
{
lean_dec(v___y_149_);
v___y_63_ = v___y_118_;
v___y_64_ = v___y_119_;
v___y_65_ = v___y_120_;
v___y_66_ = v___y_121_;
goto v___jp_62_;
}
else
{
uint8_t v_tag_153_; 
lean_dec(v_g_52_);
v_tag_153_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_153_};
return _res;
}
}
else
{
uint8_t v_tag_154_; 
lean_dec(v_g_52_);
v_tag_154_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_154_};
return _res;
}
}
}
else
{
lean_object* v___x_155_; uint8_t v___x_156_; uint8_t v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; uint8_t v___x_160_; lean_object* v___y_161_; uint8_t v___y_162_; 
v___x_155_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__13));
v___x_156_ = 0;
v___x_157_ = 0;
v___x_158_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_158_, 0, v___x_156_);
v___x_159_ = lean_unbox(v___y_122_);
lean_ctor_set_uint8(v___x_158_, 1, v___x_159_);
lean_ctor_set_uint8(v___x_158_, 2, v___x_157_);
v___x_160_ = lean_unbox(v___y_122_);
lean_dec(v___y_122_);
lean_ctor_set_uint8(v___x_158_, 3, v___x_160_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_g_52_, v___x_155_, v___x_158_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
if (v___y_162_ == 0)
{
v_val_80_ = v___y_161_;
v___y_81_ = v___y_118_;
v___y_82_ = v___y_119_;
v___y_83_ = v___y_120_;
v___y_84_ = v___y_121_;
goto v___jp_79_;
}
else
{
uint8_t v_tag_163_; 
v_tag_163_ = 1;
struct lean_results_1 _res = {v___y_161_, v_tag_163_};
return _res;
}
}
}
else
{
lean_object* v___x_125_; uint8_t v___x_126_; uint8_t v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; uint8_t v___x_130_; lean_object* v___y_131_; uint8_t v___y_132_; 
v___x_125_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__11));
v___x_126_ = 0;
v___x_127_ = 0;
v___x_128_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_128_, 0, v___x_126_);
v___x_129_ = lean_unbox(v___y_122_);
lean_ctor_set_uint8(v___x_128_, 1, v___x_129_);
lean_ctor_set_uint8(v___x_128_, 2, v___x_127_);
v___x_130_ = lean_unbox(v___y_122_);
lean_dec(v___y_122_);
lean_ctor_set_uint8(v___x_128_, 3, v___x_130_);
lean_inc_ref(v___x_128_);
lean_inc(v_g_52_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_g_52_, v___x_125_, v___x_128_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
if (v___y_132_ == 0)
{
lean_dec_ref_known(v___x_128_, 0);
lean_dec(v_g_52_);
v_val_80_ = v___y_131_;
v___y_81_ = v___y_118_;
v___y_82_ = v___y_119_;
v___y_83_ = v___y_120_;
v___y_84_ = v___y_121_;
goto v___jp_79_;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = l_Lean_Exception_isInterrupt(v___y_131_);
if (v___x_133_ == 0)
{
uint8_t v___x_134_; 
lean_inc(v___y_131_);
v___x_134_ = l_Lean_Exception_isRuntime(v___y_131_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; lean_object* v___y_136_; uint8_t v___y_137_; 
lean_dec(v___y_131_);
v___x_135_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__13));
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_g_52_, v___x_135_, v___x_128_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_136_ = _res.v0;
v___y_137_ = _res.v1;
}
if (v___y_137_ == 0)
{
v_val_80_ = v___y_136_;
v___y_81_ = v___y_118_;
v___y_82_ = v___y_119_;
v___y_83_ = v___y_120_;
v___y_84_ = v___y_121_;
goto v___jp_79_;
}
else
{
uint8_t v_tag_138_; 
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_136_, v_tag_138_};
return _res;
}
}
else
{
uint8_t v_tag_139_; 
lean_dec_ref_known(v___x_128_, 0);
lean_dec(v_g_52_);
v_tag_139_ = 1;
struct lean_results_1 _res = {v___y_131_, v_tag_139_};
return _res;
}
}
else
{
uint8_t v_tag_140_; 
lean_dec_ref_known(v___x_128_, 0);
lean_dec(v_g_52_);
v_tag_140_ = 1;
struct lean_results_1 _res = {v___y_131_, v_tag_140_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_164_; 
lean_dec(v_g_52_);
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_122_, v_tag_164_};
return _res;
}
}
}
else
{
uint8_t v_tag_217_; 
lean_dec(v_g_52_);
v_tag_217_ = 1;
struct lean_results_1 _res = {v___y_115_, v_tag_217_};
return _res;
}
}
else
{
uint8_t v_tag_218_; 
lean_dec(v_g_52_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_113_, v_tag_218_};
return _res;
}
v___jp_59_:
{
lean_object* v___x_60_; uint8_t v_tag_61_; 
v___x_60_ = lean_box(0);
v_tag_61_ = 0;
struct lean_results_1 _res = {v___x_60_, v_tag_61_};
return _res;
}
v___jp_62_:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___y_69_; uint8_t v___y_70_; 
v___x_67_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__2));
v___x_68_ = ((lean_object*)(l_Lean_MVarId_falseOrByContra___closed__3));
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_g_52_, v___x_67_, v___x_68_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
if (v___y_70_ == 0)
{
if (!lean_is_scalar(v___y_69_))
{
lean_object* v_tail_71_; 
v_tail_71_ = lean_ctor_get(v___y_69_, 1);
if (lean_obj_tag(v_tail_71_) == 0)
{
lean_object* v_head_72_; lean_object* v___x_73_; uint8_t v_tag_74_; 
v_head_72_ = lean_ctor_get(v___y_69_, 0);
lean_inc(v_head_72_);
lean_dec_ref_known(v___y_69_, 2);
v___x_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_73_, 0, v_head_72_);
v_tag_74_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
else
{
lean_object* v___x_75_; 
lean_dec_ref_known(v___y_69_, 2);
v___x_75_ = lean_obj_once(&l_Lean_MVarId_falseOrByContra___closed__7, &l_Lean_MVarId_falseOrByContra___closed__7_once, _init_l_Lean_MVarId_falseOrByContra___closed__7);
return l_panic___at___00Lean_MVarId_falseOrByContra_spec__0(v___x_75_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
}
}
else
{
goto v___jp_59_;
}
}
else
{
uint8_t v_tag_78_; 
v_tag_78_ = 1;
struct lean_results_1 _res = {v___y_69_, v_tag_78_};
return _res;
}
}
v___jp_79_:
{
if (!lean_is_scalar(v_val_80_))
{
lean_object* v_tail_85_; 
v_tail_85_ = lean_ctor_get(v_val_80_, 1);
if (lean_obj_tag(v_tail_85_) == 0)
{
lean_object* v_head_86_; uint8_t v___x_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
v_head_86_ = lean_ctor_get(v_val_80_, 0);
lean_inc(v_head_86_);
lean_dec_ref_known(v_val_80_, 2);
v___x_87_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_head_86_, v___x_87_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
lean_object* v_snd_90_; lean_object* v___x_91_; uint8_t v_tag_92_; 
v_snd_90_ = lean_ctor_get(v___y_88_, 1);
lean_inc(v_snd_90_);
lean_dec(v___y_88_);
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v_snd_90_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
else
{
uint8_t v_tag_93_; 
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_88_, v_tag_93_};
return _res;
}
}
else
{
lean_object* v___x_94_; 
lean_dec_ref_known(v_val_80_, 2);
v___x_94_ = lean_obj_once(&l_Lean_MVarId_falseOrByContra___closed__8, &l_Lean_MVarId_falseOrByContra___closed__8_once, _init_l_Lean_MVarId_falseOrByContra___closed__8);
return l_panic___at___00Lean_MVarId_falseOrByContra_spec__0(v___x_94_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
}
}
else
{
goto v___jp_59_;
}
}
v___jp_97_:
{
if (lean_ptr_tag(v___y_98_) == 0)
{
lean_object* v_a_99_; lean_object* v_snd_100_; 
v_a_99_ = lean_ctor_get(v___y_98_, 0);
lean_inc(v_a_99_);
lean_dec_ref_known(v___y_98_, 1);
v_snd_100_ = lean_ctor_get(v_a_99_, 1);
lean_inc(v_snd_100_);
lean_dec(v_a_99_);
v_g_52_ = v_snd_100_;
goto _start;
}
else
{
lean_object* v_a_103_; uint8_t v_tag_104_; 
v_a_103_ = lean_ctor_get(v___y_98_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v___y_98_, 1);
v_tag_104_ = 1;
struct lean_results_1 _res = {v_a_103_, v_tag_104_};
return _res;
}
}
v___jp_105_:
{
if (lean_ptr_tag(v___y_106_) == 0)
{
lean_object* v_a_107_; lean_object* v_snd_108_; 
v_a_107_ = lean_ctor_get(v___y_106_, 0);
lean_inc(v_a_107_);
lean_dec_ref_known(v___y_106_, 1);
v_snd_108_ = lean_ctor_get(v_a_107_, 1);
lean_inc(v_snd_108_);
lean_dec(v_a_107_);
v_g_52_ = v_snd_108_;
goto _start;
}
else
{
lean_object* v_a_111_; uint8_t v_tag_112_; 
v_a_111_ = lean_ctor_get(v___y_106_, 0);
lean_inc(v_a_111_);
lean_dec_ref_known(v___y_106_, 1);
v_tag_112_ = 1;
struct lean_results_1 _res = {v_a_111_, v_tag_112_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_falseOrByContra___boxed(lean_object* v_g_219_, lean_object* v_useClassical_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
{
struct lean_results_1 _res = l_Lean_MVarId_falseOrByContra(v_g_219_, v_useClassical_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_useClassical_220_);
return v_res_226_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_227_ = lean_box(0);
v___x_228_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
lean_ctor_set(v___x_229_, 1, v___x_227_);
return v___x_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg(){
_start:
{
lean_object* v___x_231_; uint8_t v_tag_232_; 
v___x_231_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___closed__0);
v_tag_232_ = 1;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg___boxed(lean_object* v___y_233_){
_start:
{
lean_object* v_res_234_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg();
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
return v_res_234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0(lean_object* v_00_u03b1_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___boxed(lean_object* v_00_u03b1_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0(v_00_u03b1_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
return v_res_257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_elabFalseOrByContra___lam__0(lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___y_267_; uint8_t v___y_268_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_259_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v___y_267_ = _res.v0;
v___y_268_ = _res.v1;
}
if (v___y_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v___x_269_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_falseOrByContra(v___y_267_, v___x_269_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
if (lean_obj_tag(v___y_270_) == 1)
{
lean_object* v_val_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v_val_272_ = lean_ctor_get(v___y_270_, 0);
lean_inc(v_val_272_);
lean_dec_ref_known(v___y_270_, 1);
v___x_273_ = lean_box(0);
v___x_274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_274_, 0, v_val_272_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_274_, v___y_259_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
}
else
{
lean_object* v___x_277_; 
lean_dec(v___y_270_);
v___x_277_ = lean_box(0);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_277_, v___y_259_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
}
}
else
{
uint8_t v_tag_280_; 
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_280_};
return _res;
}
}
else
{
uint8_t v_tag_281_; 
v_tag_281_ = 1;
struct lean_results_1 _res = {v___y_267_, v_tag_281_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_elabFalseOrByContra___lam__0___boxed(lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l_Lean_MVarId_elabFalseOrByContra___lam__0(v___y_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_elabFalseOrByContra(lean_object* v_x_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = ((lean_object*)(l_Lean_MVarId_elabFalseOrByContra___closed__4));
v___x_313_ = l_Lean_Syntax_isOfKind(v_x_302_, v___x_312_);
if (v___x_313_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_MVarId_elabFalseOrByContra_spec__0___redArg();
}
else
{
lean_object* v___f_316_; 
v___f_316_ = ((lean_object*)(l_Lean_MVarId_elabFalseOrByContra___closed__5));
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_316_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_elabFalseOrByContra___boxed(lean_object* v_x_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
{
struct lean_results_1 _res = l_Lean_MVarId_elabFalseOrByContra(v_x_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
return v_res_329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1(){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_337_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_338_ = ((lean_object*)(l_Lean_MVarId_elabFalseOrByContra___closed__4));
v___x_339_ = ((lean_object*)(l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2));
v___x_340_ = lean_alloc_closure((void*)(l_Lean_MVarId_elabFalseOrByContra___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_337_, v___x_338_, v___x_339_, v___x_340_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___boxed(lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1();
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3(){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = ((lean_object*)(l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___closed__2));
v___x_372_ = ((lean_object*)(l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_371_, v___x_372_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___boxed(lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3();
v_res_376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_376_, 0, _res.v0);
}
return v_res_376_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_FalseOrByContra(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_FalseOrByContra_0__Lean_MVarId_elabFalseOrByContra___regBuiltin_Lean_MVarId_elabFalseOrByContra_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_FalseOrByContra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_FalseOrByContra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_FalseOrByContra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_FalseOrByContra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_FalseOrByContra(builtin);
}
#ifdef __cplusplus
}
#endif
