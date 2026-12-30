// Lean compiler output
// Module: Lean.Elab.Tactic.Grind.Norm
// Imports: import Lean.Elab.Tactic.Grind.Config import Lean.Meta.Tactic.Grind.Main import Lean.Meta.Tactic.Grind.NormSym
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
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
extern lean_object* l_Lean_pp_funBinderTypes;
extern lean_object* l_Lean_pp_match;
extern lean_object* l_Lean_pp_explicit;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_elabGrindConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_normLegacy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_normSym___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_GrindM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_applySimpResultToTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Syntax_getAtomVal(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "`grind_norm` discrepancy"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nlegacy:"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\nsym:"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = " (in hidden arguments)"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sym"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__1_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__0_value)} };
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*19 + 40, .m_other = 19, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindNorm"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(91, 65, 49, 255, 194, 192, 55, 64)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__6_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__7_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__9_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(243, 88, 6, 248, 93, 59, 25, 68)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Norm"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__12_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(105, 227, 116, 195, 231, 106, 69, 16)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(172, 192, 202, 154, 36, 176, 62, 6)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__15 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__15_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 12, 184, 181, 218, 208, 171, 246)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__16 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__16_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(59, 178, 245, 218, 212, 66, 68, 138)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__17 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__17_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(58, 180, 2, 251, 15, 183, 219, 39)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__18 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__18_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "evalGrindNorm"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__19 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__19_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__18_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(84, 95, 63, 153, 84, 50, 113, 139)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__20 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__20_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___redArg(lean_object* v_legacy_22_){
_start:
{
lean_inc(v_legacy_22_);
return v_legacy_22_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___redArg___boxed(lean_object* v_legacy_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___redArg(v_legacy_23_);
lean_dec(v_legacy_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_legacy_28_){
_start:
{
lean_inc(v_legacy_28_);
return v_legacy_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_legacy_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_legacy_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_legacy_32_);
lean_dec(v_legacy_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___redArg(lean_object* v_sym_35_){
_start:
{
lean_inc(v_sym_35_);
return v_sym_35_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___redArg___boxed(lean_object* v_sym_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___redArg(v_sym_36_);
lean_dec(v_sym_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_sym_41_){
_start:
{
lean_inc(v_sym_41_);
return v_sym_41_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_sym_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_sym_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_sym_45_);
lean_dec(v_sym_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___redArg(lean_object* v_check_48_){
_start:
{
lean_inc(v_check_48_);
return v_check_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___redArg___boxed(lean_object* v_check_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___redArg(v_check_49_);
lean_dec(v_check_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_check_54_){
_start:
{
lean_inc(v_check_54_);
return v_check_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_check_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_NormMode_check_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_check_58_);
lean_dec(v_check_58_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg(lean_object* v_e_61_, lean_object* v___y_62_){
_start:
{
uint8_t v___x_64_; 
v___x_64_ = l_Lean_Expr_hasMVar(v_e_61_);
if (v___x_64_ == 0)
{
uint8_t v_tag_65_; 
v_tag_65_ = 0;
struct lean_results_1 _res = {v_e_61_, v_tag_65_};
return _res;
}
else
{
lean_object* v___x_66_; lean_object* v_mctx_67_; lean_object* v___x_68_; lean_object* v_fst_69_; lean_object* v_snd_70_; lean_object* v___x_71_; lean_object* v_cache_72_; lean_object* v_zetaDeltaFVarIds_73_; lean_object* v_postponed_74_; lean_object* v_diag_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_84_; 
v___x_66_ = lean_st_ref_get(v___y_62_);
v_mctx_67_ = lean_ctor_get(v___x_66_, 0);
lean_inc_ref(v_mctx_67_);
lean_dec(v___x_66_);
v___x_68_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_61_, v_mctx_67_);
v_fst_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_fst_69_);
v_snd_70_ = lean_ctor_get(v___x_68_, 1);
lean_inc(v_snd_70_);
lean_dec_ref(v___x_68_);
v___x_71_ = lean_st_ref_take(v___y_62_);
v_cache_72_ = lean_ctor_get(v___x_71_, 1);
v_zetaDeltaFVarIds_73_ = lean_ctor_get(v___x_71_, 2);
v_postponed_74_ = lean_ctor_get(v___x_71_, 3);
v_diag_75_ = lean_ctor_get(v___x_71_, 4);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_71_);
if (v_isSharedCheck_84_ == 0)
{
lean_object* v_unused_85_; 
v_unused_85_ = lean_ctor_get(v___x_71_, 0);
lean_dec(v_unused_85_);
v___x_77_ = v___x_71_;
v_isShared_78_ = v_isSharedCheck_84_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_diag_75_);
lean_inc(v_postponed_74_);
lean_inc(v_zetaDeltaFVarIds_73_);
lean_inc(v_cache_72_);
lean_dec(v___x_71_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_84_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
lean_object* v___x_80_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 0, v_snd_70_);
v___x_80_ = v___x_77_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_snd_70_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_cache_72_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v_zetaDeltaFVarIds_73_);
lean_ctor_set(v_reuseFailAlloc_83_, 3, v_postponed_74_);
lean_ctor_set(v_reuseFailAlloc_83_, 4, v_diag_75_);
v___x_80_ = v_reuseFailAlloc_83_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
lean_object* v___x_81_; uint8_t v_tag_82_; 
v___x_81_ = lean_st_ref_put(v___y_62_, v___x_80_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v_fst_69_, v_tag_82_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg___boxed(lean_object* v_e_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg(v_e_86_, v___y_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec(v___y_87_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1(lean_object* v_e_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg(v_e_90_, v___y_96_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___boxed(lean_object* v_e_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1(v_e_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3(lean_object* v_opts_113_, lean_object* v_opt_114_){
_start:
{
lean_object* v_name_115_; lean_object* v_defValue_116_; lean_object* v_map_117_; lean_object* v___x_118_; 
v_name_115_ = lean_ctor_get(v_opt_114_, 0);
v_defValue_116_ = lean_ctor_get(v_opt_114_, 1);
v_map_117_ = lean_ctor_get(v_opts_113_, 0);
v___x_118_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_117_, v_name_115_);
if (!lean_is_scalar(v___x_118_))
{
lean_object* v_val_119_; 
v_val_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_val_119_);
lean_dec_ref_known(v___x_118_, 1);
if (lean_obj_tag(v_val_119_) == 3)
{
lean_object* v_v_120_; 
v_v_120_ = lean_ctor_get(v_val_119_, 0);
lean_inc(v_v_120_);
lean_dec_ref_known(v_val_119_, 1);
return v_v_120_;
}
else
{
lean_dec(v_val_119_);
lean_inc(v_defValue_116_);
return v_defValue_116_;
}
}
else
{
lean_inc(v_defValue_116_);
return v_defValue_116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3___boxed(lean_object* v_opts_121_, lean_object* v_opt_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3(v_opts_121_, v_opt_122_);
lean_dec_ref(v_opt_122_);
lean_dec_ref(v_opts_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0(lean_object* v_o_127_, lean_object* v_k_128_, uint8_t v_v_129_){
_start:
{
lean_object* v_map_130_; uint8_t v_hasTrace_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_145_; 
v_map_130_ = lean_ctor_get(v_o_127_, 0);
v_hasTrace_131_ = lean_ctor_get_uint8(v_o_127_, sizeof(void*)*1);
v_isSharedCheck_145_ = !lean_is_exclusive(v_o_127_);
if (v_isSharedCheck_145_ == 0)
{
v___x_133_ = v_o_127_;
v_isShared_134_ = v_isSharedCheck_145_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_map_130_);
lean_dec(v_o_127_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_145_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_135_, 0, v_v_129_);
lean_inc(v_k_128_);
v___x_136_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_128_, v___x_135_, v_map_130_);
if (v_hasTrace_131_ == 0)
{
lean_object* v___x_137_; uint8_t v___x_138_; lean_object* v___x_140_; 
v___x_137_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___closed__1));
v___x_138_ = l_Lean_Name_isPrefixOf(v___x_137_, v_k_128_);
lean_dec(v_k_128_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_136_);
v___x_140_ = v___x_133_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_136_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_ctor_set_uint8(v___x_140_, sizeof(void*)*1, v___x_138_);
return v___x_140_;
}
}
else
{
lean_object* v___x_143_; 
lean_dec(v_k_128_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_136_);
v___x_143_ = v___x_133_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_136_);
lean_ctor_set_uint8(v_reuseFailAlloc_144_, sizeof(void*)*1, v_hasTrace_131_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
return v___x_143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0___boxed(lean_object* v_o_146_, lean_object* v_k_147_, lean_object* v_v_148_){
_start:
{
uint8_t v_v_boxed_149_; lean_object* v_res_150_; 
v_v_boxed_149_ = lean_unbox(v_v_148_);
v_res_150_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0(v_o_146_, v_k_147_, v_v_boxed_149_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(lean_object* v_opts_151_, lean_object* v_opt_152_, uint8_t v_val_153_){
_start:
{
lean_object* v_name_154_; lean_object* v___x_155_; 
v_name_154_ = lean_ctor_get(v_opt_152_, 0);
lean_inc(v_name_154_);
lean_dec_ref(v_opt_152_);
v___x_155_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0_spec__0(v_opts_151_, v_name_154_, v_val_153_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0___boxed(lean_object* v_opts_156_, lean_object* v_opt_157_, lean_object* v_val_158_){
_start:
{
uint8_t v_val_boxed_159_; lean_object* v_res_160_; 
v_val_boxed_159_ = lean_unbox(v_val_158_);
v_res_160_ = l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(v_opts_156_, v_opt_157_, v_val_boxed_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0(uint8_t v___x_161_, uint8_t v___x_162_, lean_object* v_o_163_){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_164_ = l_Lean_pp_funBinderTypes;
v___x_165_ = l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(v_o_163_, v___x_164_, v___x_161_);
v___x_166_ = l_Lean_pp_match;
v___x_167_ = l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(v___x_165_, v___x_166_, v___x_162_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0___boxed(lean_object* v___x_168_, lean_object* v___x_169_, lean_object* v_o_170_){
_start:
{
uint8_t v___x_46579__boxed_171_; uint8_t v___x_46580__boxed_172_; lean_object* v_res_173_; 
v___x_46579__boxed_171_ = lean_unbox(v___x_168_);
v___x_46580__boxed_172_ = lean_unbox(v___x_169_);
v_res_173_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__0(v___x_46579__boxed_171_, v___x_46580__boxed_172_, v_o_170_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1(uint8_t v___x_174_, lean_object* v_x_175_){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = l_Lean_pp_explicit;
v___x_177_ = l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(v_x_175_, v___x_176_, v___x_174_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1___boxed(lean_object* v___x_178_, lean_object* v_x_179_){
_start:
{
uint8_t v___x_46593__boxed_180_; lean_object* v_res_181_; 
v___x_46593__boxed_180_ = lean_unbox(v___x_178_);
v_res_181_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__1(v___x_46593__boxed_180_, v_x_179_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2(uint8_t v___x_182_, lean_object* v___f_183_, lean_object* v_o_184_){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_185_ = l_Lean_pp_explicit;
v___x_186_ = l_Lean_Option_set___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__0(v_o_184_, v___x_185_, v___x_182_);
v___x_187_ = lean_apply_1(v___f_183_, v___x_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2___boxed(lean_object* v___x_188_, lean_object* v___f_189_, lean_object* v_o_190_){
_start:
{
uint8_t v___x_46603__boxed_191_; lean_object* v_res_192_; 
v___x_46603__boxed_191_ = lean_unbox(v___x_188_);
v_res_192_ = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__2(v___x_46603__boxed_191_, v___f_189_, v_o_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3(lean_object* v_msgData_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v___x_199_; lean_object* v_env_200_; uint8_t v___x_201_; lean_object* v_env_202_; lean_object* v___x_203_; lean_object* v_toCold_204_; lean_object* v_mctx_205_; lean_object* v_lctx_206_; lean_object* v_options_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v_tag_210_; 
v___x_199_ = lean_st_ref_get(v___y_197_);
v_env_200_ = lean_ctor_get(v___x_199_, 0);
lean_inc_ref(v_env_200_);
lean_dec(v___x_199_);
v___x_201_ = 0;
v_env_202_ = l_Lean_Environment_setRecordingDeps(v_env_200_, v___x_201_);
v___x_203_ = lean_st_ref_get(v___y_195_);
v_toCold_204_ = lean_ctor_get(v___y_196_, 0);
v_mctx_205_ = lean_ctor_get(v___x_203_, 0);
lean_inc_ref(v_mctx_205_);
lean_dec(v___x_203_);
v_lctx_206_ = lean_ctor_get(v___y_194_, 2);
v_options_207_ = lean_ctor_get(v_toCold_204_, 2);
lean_inc_ref(v_options_207_);
lean_inc_ref(v_lctx_206_);
v___x_208_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_208_, 0, v_env_202_);
lean_ctor_set(v___x_208_, 1, v_mctx_205_);
lean_ctor_set(v___x_208_, 2, v_lctx_206_);
lean_ctor_set(v___x_208_, 3, v_options_207_);
v___x_209_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
lean_ctor_set(v___x_209_, 1, v_msgData_193_);
v_tag_210_ = 0;
struct lean_results_1 _res = {v___x_209_, v_tag_210_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3___boxed(lean_object* v_msgData_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3(v_msgData_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec(v___y_215_);
lean_dec_ref(v___y_214_);
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
return v_res_217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(lean_object* v_msg_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
lean_object* v_ref_224_; lean_object* v___y_225_; uint8_t v___y_226_; lean_object* v___x_227_; uint8_t v_tag_228_; 
v_ref_224_ = lean_ctor_get(v___y_221_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2_spec__3(v_msg_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
lean_inc(v_ref_224_);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v_ref_224_);
lean_ctor_set(v___x_227_, 1, v___y_225_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg___boxed(lean_object* v_msg_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v_res_235_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(v_msg_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_);
v_res_235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_235_, 0, _res.v0);
}
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
return v_res_235_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__0));
v___x_238_ = l_Lean_stringToMessageData(v___x_237_);
return v___x_238_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__2));
v___x_241_ = l_Lean_stringToMessageData(v___x_240_);
return v___x_241_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__4));
v___x_244_ = l_Lean_stringToMessageData(v___x_243_);
return v___x_244_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3(lean_object* v_a_247_, lean_object* v_a_248_, uint8_t v_hidden_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_){
_start:
{
lean_object* v___y_256_; 
if (v_hidden_249_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__6));
v___y_256_ = v___x_270_;
goto v___jp_255_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__7));
v___y_256_ = v___x_271_;
goto v___jp_255_;
}
v___jp_255_:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_257_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1);
lean_inc_ref(v___y_256_);
v___x_258_ = l_Lean_stringToMessageData(v___y_256_);
v___x_259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_259_, 0, v___x_257_);
lean_ctor_set(v___x_259_, 1, v___x_258_);
v___x_260_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3);
v___x_261_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_259_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
v___x_262_ = l_Lean_indentExpr(v_a_247_);
v___x_263_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_261_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5);
v___x_265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = l_Lean_indentExpr(v_a_248_);
v___x_267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_265_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(v___x_267_, v___y_250_, v___y_251_, v___y_252_, v___y_253_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___boxed(lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_hidden_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
uint8_t v_hidden_boxed_280_; lean_object* v_res_281_; 
v_hidden_boxed_280_ = lean_unbox(v_hidden_274_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3(v_a_272_, v_a_273_, v_hidden_boxed_280_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
return v_res_281_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__7));
v___x_283_ = l_Lean_stringToMessageData(v___x_282_);
return v___x_283_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__0);
v___x_285_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__1);
v___x_286_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
lean_ctor_set(v___x_286_, 1, v___x_284_);
return v___x_286_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__3);
v___x_288_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__1);
v___x_289_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
return v___x_289_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_290_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__3);
v___x_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
return v___x_292_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__4);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg(lean_object* v_a_295_, lean_object* v_a_296_, size_t v___x_297_, size_t v___x_298_, lean_object* v_as_x27_299_, lean_object* v_b_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
if (!lean_is_scalar(v_as_x27_299_))
{
lean_object* v_toCold_307_; lean_object* v_head_308_; lean_object* v_tail_309_; lean_object* v_currRecDepth_310_; lean_object* v_ref_311_; uint8_t v_suppressElabErrors_312_; uint8_t v_checkDeprecated_313_; uint8_t v_isRecordingDeps_314_; lean_object* v_fileName_315_; lean_object* v_fileMap_316_; lean_object* v_options_317_; lean_object* v_currNamespace_318_; lean_object* v_openDecls_319_; lean_object* v_initHeartbeats_320_; lean_object* v_maxHeartbeats_321_; lean_object* v_quotContext_322_; lean_object* v_currMacroScope_323_; lean_object* v_cancelTk_x3f_324_; lean_object* v_inheritedTraceOptions_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___y_329_; uint16_t v___y_330_; lean_object* v_fileName_331_; lean_object* v_fileMap_332_; lean_object* v_currNamespace_333_; lean_object* v_openDecls_334_; lean_object* v_initHeartbeats_335_; lean_object* v_maxHeartbeats_336_; lean_object* v_quotContext_337_; lean_object* v_currMacroScope_338_; lean_object* v_cancelTk_x3f_339_; lean_object* v_inheritedTraceOptions_340_; lean_object* v_currRecDepth_341_; lean_object* v_ref_342_; uint8_t v_suppressElabErrors_343_; uint8_t v_checkDeprecated_344_; uint8_t v_isRecordingDeps_345_; lean_object* v___y_346_; lean_object* v___y_373_; uint8_t v___y_374_; uint16_t v___y_375_; lean_object* v___y_398_; uint16_t v___y_399_; uint8_t v___y_400_; uint8_t v___y_401_; uint8_t v___x_402_; lean_object* v___y_404_; 
v_toCold_307_ = lean_ctor_get(v___y_303_, 0);
v_head_308_ = lean_ctor_get(v_as_x27_299_, 0);
v_tail_309_ = lean_ctor_get(v_as_x27_299_, 1);
v_currRecDepth_310_ = lean_ctor_get(v___y_303_, 1);
v_ref_311_ = lean_ctor_get(v___y_303_, 2);
v_suppressElabErrors_312_ = lean_ctor_get_uint8(v___y_303_, sizeof(void*)*3 + 2);
v_checkDeprecated_313_ = lean_ctor_get_uint8(v___y_303_, sizeof(void*)*3 + 3);
v_isRecordingDeps_314_ = lean_ctor_get_uint8(v___y_303_, sizeof(void*)*3 + 4);
v_fileName_315_ = lean_ctor_get(v_toCold_307_, 0);
v_fileMap_316_ = lean_ctor_get(v_toCold_307_, 1);
v_options_317_ = lean_ctor_get(v_toCold_307_, 2);
v_currNamespace_318_ = lean_ctor_get(v_toCold_307_, 4);
v_openDecls_319_ = lean_ctor_get(v_toCold_307_, 5);
v_initHeartbeats_320_ = lean_ctor_get(v_toCold_307_, 6);
v_maxHeartbeats_321_ = lean_ctor_get(v_toCold_307_, 7);
v_quotContext_322_ = lean_ctor_get(v_toCold_307_, 8);
v_currMacroScope_323_ = lean_ctor_get(v_toCold_307_, 9);
v_cancelTk_x3f_324_ = lean_ctor_get(v_toCold_307_, 10);
v_inheritedTraceOptions_325_ = lean_ctor_get(v_toCold_307_, 11);
v___x_326_ = lean_box(0);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_402_ = lean_usize_dec_eq(v___x_297_, v___x_298_);
if (v_isRecordingDeps_314_ == 0)
{
lean_object* v___x_414_; 
lean_inc(v_head_308_);
lean_inc_ref(v_options_317_);
v___x_414_ = lean_apply_1(v_head_308_, v_options_317_);
v___y_404_ = v___x_414_;
goto v___jp_403_;
}
else
{
lean_object* v___x_415_; 
lean_inc_ref(v_options_317_);
v___x_415_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_317_);
v___y_404_ = v___x_415_;
goto v___jp_403_;
}
v___jp_328_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; 
v___x_347_ = l_Lean_maxRecDepth;
v___x_348_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3(v___y_329_, v___x_347_);
v___x_349_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_349_, 0, v_fileName_331_);
lean_ctor_set(v___x_349_, 1, v_fileMap_332_);
lean_ctor_set(v___x_349_, 2, v___y_329_);
lean_ctor_set(v___x_349_, 3, v___x_348_);
lean_ctor_set(v___x_349_, 4, v_currNamespace_333_);
lean_ctor_set(v___x_349_, 5, v_openDecls_334_);
lean_ctor_set(v___x_349_, 6, v_initHeartbeats_335_);
lean_ctor_set(v___x_349_, 7, v_maxHeartbeats_336_);
lean_ctor_set(v___x_349_, 8, v_quotContext_337_);
lean_ctor_set(v___x_349_, 9, v_currMacroScope_338_);
lean_ctor_set(v___x_349_, 10, v_cancelTk_x3f_339_);
lean_ctor_set(v___x_349_, 11, v_inheritedTraceOptions_340_);
lean_inc(v_ref_342_);
lean_inc(v_currRecDepth_341_);
v___x_350_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v_currRecDepth_341_);
lean_ctor_set(v___x_350_, 2, v_ref_342_);
lean_ctor_set_uint16(v___x_350_, sizeof(void*)*3, v___y_330_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 2, v_suppressElabErrors_343_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 3, v_checkDeprecated_344_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 4, v_isRecordingDeps_345_);
lean_inc_ref(v_a_295_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_295_, v___y_301_, v___y_302_, v___x_350_, v___y_346_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
if (v___y_352_ == 0)
{
lean_object* v___y_353_; uint8_t v___y_354_; 
lean_inc_ref(v_a_296_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_296_, v___y_301_, v___y_302_, v___x_350_, v___y_346_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_355_ = l_Std_Format_defWidth;
v___x_356_ = l_Std_Format_pretty(v___y_351_, v___x_355_, v___x_327_, v___x_327_);
v___x_357_ = l_Std_Format_pretty(v___y_353_, v___x_355_, v___x_327_, v___x_327_);
v___x_358_ = lean_string_dec_eq(v___x_356_, v___x_357_);
lean_dec_ref(v___x_357_);
lean_dec_ref(v___x_356_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___y_366_; uint8_t v___y_367_; 
v___x_359_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2);
v___x_360_ = l_Lean_indentExpr(v_a_295_);
v___x_361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_359_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5);
v___x_363_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_361_);
lean_ctor_set(v___x_363_, 1, v___x_362_);
v___x_364_ = l_Lean_indentExpr(v_a_296_);
v___x_365_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_365_, 0, v___x_363_);
lean_ctor_set(v___x_365_, 1, v___x_364_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(v___x_365_, v___y_301_, v___y_302_, v___x_350_, v___y_346_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
lean_dec_ref_known(v___x_350_, 3);
struct lean_results_1 _res = {v___y_366_, v___y_367_};
return _res;
}
else
{
lean_dec_ref_known(v___x_350_, 3);
v_as_x27_299_ = v_tail_309_;
v_b_300_ = v___x_326_;
goto _start;
}
}
else
{
uint8_t v_tag_370_; 
lean_dec(v___y_351_);
lean_dec_ref_known(v___x_350_, 3);
lean_dec_ref(v_a_296_);
lean_dec_ref(v_a_295_);
v_tag_370_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_370_};
return _res;
}
}
else
{
uint8_t v_tag_371_; 
lean_dec_ref_known(v___x_350_, 3);
lean_dec_ref(v_a_296_);
lean_dec_ref(v_a_295_);
v_tag_371_ = 1;
struct lean_results_1 _res = {v___y_351_, v_tag_371_};
return _res;
}
}
v___jp_372_:
{
lean_object* v___x_376_; lean_object* v_env_377_; lean_object* v_nextMacroScope_378_; lean_object* v_ngen_379_; lean_object* v_auxDeclNGen_380_; lean_object* v_traceState_381_; lean_object* v_recordedDeps_382_; lean_object* v_messages_383_; lean_object* v_infoState_384_; lean_object* v_snapshotTasks_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_395_; 
v___x_376_ = lean_st_ref_take(v___y_304_);
v_env_377_ = lean_ctor_get(v___x_376_, 0);
v_nextMacroScope_378_ = lean_ctor_get(v___x_376_, 1);
v_ngen_379_ = lean_ctor_get(v___x_376_, 2);
v_auxDeclNGen_380_ = lean_ctor_get(v___x_376_, 3);
v_traceState_381_ = lean_ctor_get(v___x_376_, 4);
v_recordedDeps_382_ = lean_ctor_get(v___x_376_, 6);
v_messages_383_ = lean_ctor_get(v___x_376_, 7);
v_infoState_384_ = lean_ctor_get(v___x_376_, 8);
v_snapshotTasks_385_ = lean_ctor_get(v___x_376_, 9);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_395_ == 0)
{
lean_object* v_unused_396_; 
v_unused_396_ = lean_ctor_get(v___x_376_, 5);
lean_dec(v_unused_396_);
v___x_387_ = v___x_376_;
v_isShared_388_ = v_isSharedCheck_395_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_snapshotTasks_385_);
lean_inc(v_infoState_384_);
lean_inc(v_messages_383_);
lean_inc(v_recordedDeps_382_);
lean_inc(v_traceState_381_);
lean_inc(v_auxDeclNGen_380_);
lean_inc(v_ngen_379_);
lean_inc(v_nextMacroScope_378_);
lean_inc(v_env_377_);
lean_dec(v___x_376_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_395_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_389_ = l_Lean_Kernel_enableDiag(v_env_377_, v___y_374_);
v___x_390_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 5, v___x_390_);
lean_ctor_set(v___x_387_, 0, v___x_389_);
v___x_392_ = v___x_387_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_nextMacroScope_378_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_ngen_379_);
lean_ctor_set(v_reuseFailAlloc_394_, 3, v_auxDeclNGen_380_);
lean_ctor_set(v_reuseFailAlloc_394_, 4, v_traceState_381_);
lean_ctor_set(v_reuseFailAlloc_394_, 5, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_394_, 6, v_recordedDeps_382_);
lean_ctor_set(v_reuseFailAlloc_394_, 7, v_messages_383_);
lean_ctor_set(v_reuseFailAlloc_394_, 8, v_infoState_384_);
lean_ctor_set(v_reuseFailAlloc_394_, 9, v_snapshotTasks_385_);
v___x_392_ = v_reuseFailAlloc_394_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_393_; 
v___x_393_ = lean_st_ref_put(v___y_304_, v___x_392_);
lean_inc_ref(v_inheritedTraceOptions_325_);
lean_inc(v_cancelTk_x3f_324_);
lean_inc(v_currMacroScope_323_);
lean_inc(v_quotContext_322_);
lean_inc(v_maxHeartbeats_321_);
lean_inc(v_initHeartbeats_320_);
lean_inc(v_openDecls_319_);
lean_inc(v_currNamespace_318_);
lean_inc_ref(v_fileMap_316_);
lean_inc_ref(v_fileName_315_);
v___y_329_ = v___y_373_;
v___y_330_ = v___y_375_;
v_fileName_331_ = v_fileName_315_;
v_fileMap_332_ = v_fileMap_316_;
v_currNamespace_333_ = v_currNamespace_318_;
v_openDecls_334_ = v_openDecls_319_;
v_initHeartbeats_335_ = v_initHeartbeats_320_;
v_maxHeartbeats_336_ = v_maxHeartbeats_321_;
v_quotContext_337_ = v_quotContext_322_;
v_currMacroScope_338_ = v_currMacroScope_323_;
v_cancelTk_x3f_339_ = v_cancelTk_x3f_324_;
v_inheritedTraceOptions_340_ = v_inheritedTraceOptions_325_;
v_currRecDepth_341_ = v_currRecDepth_310_;
v_ref_342_ = v_ref_311_;
v_suppressElabErrors_343_ = v_suppressElabErrors_312_;
v_checkDeprecated_344_ = v_checkDeprecated_313_;
v_isRecordingDeps_345_ = v_isRecordingDeps_314_;
v___y_346_ = v___y_304_;
goto v___jp_328_;
}
}
}
v___jp_397_:
{
if (v___y_400_ == 0)
{
v___y_373_ = v___y_398_;
v___y_374_ = v___y_401_;
v___y_375_ = v___y_399_;
goto v___jp_372_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_325_);
lean_inc(v_cancelTk_x3f_324_);
lean_inc(v_currMacroScope_323_);
lean_inc(v_quotContext_322_);
lean_inc(v_maxHeartbeats_321_);
lean_inc(v_initHeartbeats_320_);
lean_inc(v_openDecls_319_);
lean_inc(v_currNamespace_318_);
lean_inc_ref(v_fileMap_316_);
lean_inc_ref(v_fileName_315_);
v___y_329_ = v___y_398_;
v___y_330_ = v___y_399_;
v_fileName_331_ = v_fileName_315_;
v_fileMap_332_ = v_fileMap_316_;
v_currNamespace_333_ = v_currNamespace_318_;
v_openDecls_334_ = v_openDecls_319_;
v_initHeartbeats_335_ = v_initHeartbeats_320_;
v_maxHeartbeats_336_ = v_maxHeartbeats_321_;
v_quotContext_337_ = v_quotContext_322_;
v_currMacroScope_338_ = v_currMacroScope_323_;
v_cancelTk_x3f_339_ = v_cancelTk_x3f_324_;
v_inheritedTraceOptions_340_ = v_inheritedTraceOptions_325_;
v_currRecDepth_341_ = v_currRecDepth_310_;
v_ref_342_ = v_ref_311_;
v_suppressElabErrors_343_ = v_suppressElabErrors_312_;
v_checkDeprecated_344_ = v_checkDeprecated_313_;
v_isRecordingDeps_345_ = v_isRecordingDeps_314_;
v___y_346_ = v___y_304_;
goto v___jp_328_;
}
}
v___jp_403_:
{
uint16_t v___x_405_; lean_object* v___x_406_; lean_object* v_env_407_; uint8_t v___x_408_; uint16_t v___x_409_; uint16_t v___x_410_; uint16_t v___x_411_; uint8_t v___x_412_; 
v___x_405_ = l_Lean_OptionFlags_ofOptions(v___y_404_);
v___x_406_ = lean_st_ref_get(v___y_304_);
v_env_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc_ref(v_env_407_);
lean_dec(v___x_406_);
v___x_408_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_407_);
lean_dec_ref(v_env_407_);
v___x_409_ = 512;
v___x_410_ = lean_uint16_land(v___x_405_, v___x_409_);
v___x_411_ = 0;
v___x_412_ = lean_uint16_dec_eq(v___x_410_, v___x_411_);
if (v___x_412_ == 0)
{
uint8_t v___x_413_; 
v___x_413_ = 1;
v___y_398_ = v___y_404_;
v___y_399_ = v___x_405_;
v___y_400_ = v___x_408_;
v___y_401_ = v___x_413_;
goto v___jp_397_;
}
else
{
if (v___x_402_ == 0)
{
if (v___x_408_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_325_);
lean_inc(v_cancelTk_x3f_324_);
lean_inc(v_currMacroScope_323_);
lean_inc(v_quotContext_322_);
lean_inc(v_maxHeartbeats_321_);
lean_inc(v_initHeartbeats_320_);
lean_inc(v_openDecls_319_);
lean_inc(v_currNamespace_318_);
lean_inc_ref(v_fileMap_316_);
lean_inc_ref(v_fileName_315_);
v___y_329_ = v___y_404_;
v___y_330_ = v___x_405_;
v_fileName_331_ = v_fileName_315_;
v_fileMap_332_ = v_fileMap_316_;
v_currNamespace_333_ = v_currNamespace_318_;
v_openDecls_334_ = v_openDecls_319_;
v_initHeartbeats_335_ = v_initHeartbeats_320_;
v_maxHeartbeats_336_ = v_maxHeartbeats_321_;
v_quotContext_337_ = v_quotContext_322_;
v_currMacroScope_338_ = v_currMacroScope_323_;
v_cancelTk_x3f_339_ = v_cancelTk_x3f_324_;
v_inheritedTraceOptions_340_ = v_inheritedTraceOptions_325_;
v_currRecDepth_341_ = v_currRecDepth_310_;
v_ref_342_ = v_ref_311_;
v_suppressElabErrors_343_ = v_suppressElabErrors_312_;
v_checkDeprecated_344_ = v_checkDeprecated_313_;
v_isRecordingDeps_345_ = v_isRecordingDeps_314_;
v___y_346_ = v___y_304_;
goto v___jp_328_;
}
else
{
v___y_373_ = v___y_404_;
v___y_374_ = v___x_402_;
v___y_375_ = v___x_405_;
goto v___jp_372_;
}
}
else
{
v___y_398_ = v___y_404_;
v___y_399_ = v___x_405_;
v___y_400_ = v___x_408_;
v___y_401_ = v___x_402_;
goto v___jp_397_;
}
}
}
}
else
{
uint8_t v_tag_306_; 
lean_dec_ref(v_a_296_);
lean_dec_ref(v_a_295_);
v_tag_306_ = 0;
struct lean_results_1 _res = {v_b_300_, v_tag_306_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___boxed(lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v___x_418_, lean_object* v___x_419_, lean_object* v_as_x27_420_, lean_object* v_b_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
size_t v___x_46810__boxed_427_; size_t v___x_46811__boxed_428_; lean_object* v_res_429_; 
v___x_46810__boxed_427_ = lean_unbox_usize(v___x_418_);
lean_dec(v___x_418_);
v___x_46811__boxed_428_ = lean_unbox_usize(v___x_419_);
lean_dec(v___x_419_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg(v_a_416_, v_a_417_, v___x_46810__boxed_427_, v___x_46811__boxed_428_, v_as_x27_420_, v_b_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v_as_x27_420_);
return v_res_429_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg(lean_object* v_a_430_, lean_object* v_a_431_, size_t v___x_432_, size_t v___x_433_, lean_object* v_as_434_, lean_object* v_as_x27_435_, lean_object* v_b_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
if (!lean_is_scalar(v_as_x27_435_))
{
lean_object* v_toCold_448_; lean_object* v_head_449_; lean_object* v_tail_450_; lean_object* v_currRecDepth_451_; lean_object* v_ref_452_; uint8_t v_suppressElabErrors_453_; uint8_t v_checkDeprecated_454_; uint8_t v_isRecordingDeps_455_; lean_object* v_fileName_456_; lean_object* v_fileMap_457_; lean_object* v_options_458_; lean_object* v_currNamespace_459_; lean_object* v_openDecls_460_; lean_object* v_initHeartbeats_461_; lean_object* v_maxHeartbeats_462_; lean_object* v_quotContext_463_; lean_object* v_currMacroScope_464_; lean_object* v_cancelTk_x3f_465_; lean_object* v_inheritedTraceOptions_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint16_t v___y_470_; lean_object* v___y_471_; lean_object* v_fileName_472_; lean_object* v_fileMap_473_; lean_object* v_currNamespace_474_; lean_object* v_openDecls_475_; lean_object* v_initHeartbeats_476_; lean_object* v_maxHeartbeats_477_; lean_object* v_quotContext_478_; lean_object* v_currMacroScope_479_; lean_object* v_cancelTk_x3f_480_; lean_object* v_inheritedTraceOptions_481_; lean_object* v_currRecDepth_482_; lean_object* v_ref_483_; uint8_t v_suppressElabErrors_484_; uint8_t v_checkDeprecated_485_; uint8_t v_isRecordingDeps_486_; lean_object* v___y_487_; uint16_t v___y_514_; lean_object* v___y_515_; uint8_t v___y_516_; uint16_t v___y_539_; uint8_t v___y_540_; lean_object* v___y_541_; uint8_t v___y_542_; uint8_t v___x_543_; lean_object* v___y_545_; 
v_toCold_448_ = lean_ctor_get(v___y_444_, 0);
v_head_449_ = lean_ctor_get(v_as_x27_435_, 0);
v_tail_450_ = lean_ctor_get(v_as_x27_435_, 1);
v_currRecDepth_451_ = lean_ctor_get(v___y_444_, 1);
v_ref_452_ = lean_ctor_get(v___y_444_, 2);
v_suppressElabErrors_453_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 2);
v_checkDeprecated_454_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 3);
v_isRecordingDeps_455_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 4);
v_fileName_456_ = lean_ctor_get(v_toCold_448_, 0);
v_fileMap_457_ = lean_ctor_get(v_toCold_448_, 1);
v_options_458_ = lean_ctor_get(v_toCold_448_, 2);
v_currNamespace_459_ = lean_ctor_get(v_toCold_448_, 4);
v_openDecls_460_ = lean_ctor_get(v_toCold_448_, 5);
v_initHeartbeats_461_ = lean_ctor_get(v_toCold_448_, 6);
v_maxHeartbeats_462_ = lean_ctor_get(v_toCold_448_, 7);
v_quotContext_463_ = lean_ctor_get(v_toCold_448_, 8);
v_currMacroScope_464_ = lean_ctor_get(v_toCold_448_, 9);
v_cancelTk_x3f_465_ = lean_ctor_get(v_toCold_448_, 10);
v_inheritedTraceOptions_466_ = lean_ctor_get(v_toCold_448_, 11);
v___x_467_ = lean_box(0);
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_543_ = lean_usize_dec_eq(v___x_432_, v___x_433_);
if (v_isRecordingDeps_455_ == 0)
{
lean_object* v___x_555_; 
lean_inc(v_head_449_);
lean_inc_ref(v_options_458_);
v___x_555_ = lean_apply_1(v_head_449_, v_options_458_);
v___y_545_ = v___x_555_;
goto v___jp_544_;
}
else
{
lean_object* v___x_556_; 
lean_inc_ref(v_options_458_);
v___x_556_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_458_);
v___y_545_ = v___x_556_;
goto v___jp_544_;
}
v___jp_469_:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v___x_488_ = l_Lean_maxRecDepth;
v___x_489_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__3(v___y_471_, v___x_488_);
v___x_490_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_490_, 0, v_fileName_472_);
lean_ctor_set(v___x_490_, 1, v_fileMap_473_);
lean_ctor_set(v___x_490_, 2, v___y_471_);
lean_ctor_set(v___x_490_, 3, v___x_489_);
lean_ctor_set(v___x_490_, 4, v_currNamespace_474_);
lean_ctor_set(v___x_490_, 5, v_openDecls_475_);
lean_ctor_set(v___x_490_, 6, v_initHeartbeats_476_);
lean_ctor_set(v___x_490_, 7, v_maxHeartbeats_477_);
lean_ctor_set(v___x_490_, 8, v_quotContext_478_);
lean_ctor_set(v___x_490_, 9, v_currMacroScope_479_);
lean_ctor_set(v___x_490_, 10, v_cancelTk_x3f_480_);
lean_ctor_set(v___x_490_, 11, v_inheritedTraceOptions_481_);
lean_inc(v_ref_483_);
lean_inc(v_currRecDepth_482_);
v___x_491_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_491_, 0, v___x_490_);
lean_ctor_set(v___x_491_, 1, v_currRecDepth_482_);
lean_ctor_set(v___x_491_, 2, v_ref_483_);
lean_ctor_set_uint16(v___x_491_, sizeof(void*)*3, v___y_470_);
lean_ctor_set_uint8(v___x_491_, sizeof(void*)*3 + 2, v_suppressElabErrors_484_);
lean_ctor_set_uint8(v___x_491_, sizeof(void*)*3 + 3, v_checkDeprecated_485_);
lean_ctor_set_uint8(v___x_491_, sizeof(void*)*3 + 4, v_isRecordingDeps_486_);
lean_inc_ref(v_a_430_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_430_, v___y_442_, v___y_443_, v___x_491_, v___y_487_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
lean_object* v___y_494_; uint8_t v___y_495_; 
lean_inc_ref(v_a_431_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_431_, v___y_442_, v___y_443_, v___x_491_, v___y_487_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_496_ = l_Std_Format_defWidth;
v___x_497_ = l_Std_Format_pretty(v___y_492_, v___x_496_, v___x_468_, v___x_468_);
v___x_498_ = l_Std_Format_pretty(v___y_494_, v___x_496_, v___x_468_, v___x_468_);
v___x_499_ = lean_string_dec_eq(v___x_497_, v___x_498_);
lean_dec_ref(v___x_498_);
lean_dec_ref(v___x_497_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
v___x_500_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__2);
v___x_501_ = l_Lean_indentExpr(v_a_430_);
v___x_502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_500_);
lean_ctor_set(v___x_502_, 1, v___x_501_);
v___x_503_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5, &l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5_once, _init_l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3___closed__5);
v___x_504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v___x_505_ = l_Lean_indentExpr(v_a_431_);
v___x_506_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_504_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(v___x_506_, v___y_442_, v___y_443_, v___x_491_, v___y_487_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
lean_dec_ref_known(v___x_491_, 3);
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
else
{
lean_dec_ref_known(v___x_491_, 3);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg(v_a_430_, v_a_431_, v___x_432_, v___x_433_, v_tail_450_, v___x_467_, v___y_442_, v___y_443_, v___y_444_, v___y_445_);
}
}
else
{
uint8_t v_tag_511_; 
lean_dec(v___y_492_);
lean_dec_ref_known(v___x_491_, 3);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
v_tag_511_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_511_};
return _res;
}
}
else
{
uint8_t v_tag_512_; 
lean_dec_ref_known(v___x_491_, 3);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_512_};
return _res;
}
}
v___jp_513_:
{
lean_object* v___x_517_; lean_object* v_env_518_; lean_object* v_nextMacroScope_519_; lean_object* v_ngen_520_; lean_object* v_auxDeclNGen_521_; lean_object* v_traceState_522_; lean_object* v_recordedDeps_523_; lean_object* v_messages_524_; lean_object* v_infoState_525_; lean_object* v_snapshotTasks_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_536_; 
v___x_517_ = lean_st_ref_take(v___y_445_);
v_env_518_ = lean_ctor_get(v___x_517_, 0);
v_nextMacroScope_519_ = lean_ctor_get(v___x_517_, 1);
v_ngen_520_ = lean_ctor_get(v___x_517_, 2);
v_auxDeclNGen_521_ = lean_ctor_get(v___x_517_, 3);
v_traceState_522_ = lean_ctor_get(v___x_517_, 4);
v_recordedDeps_523_ = lean_ctor_get(v___x_517_, 6);
v_messages_524_ = lean_ctor_get(v___x_517_, 7);
v_infoState_525_ = lean_ctor_get(v___x_517_, 8);
v_snapshotTasks_526_ = lean_ctor_get(v___x_517_, 9);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_517_);
if (v_isSharedCheck_536_ == 0)
{
lean_object* v_unused_537_; 
v_unused_537_ = lean_ctor_get(v___x_517_, 5);
lean_dec(v_unused_537_);
v___x_528_ = v___x_517_;
v_isShared_529_ = v_isSharedCheck_536_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_snapshotTasks_526_);
lean_inc(v_infoState_525_);
lean_inc(v_messages_524_);
lean_inc(v_recordedDeps_523_);
lean_inc(v_traceState_522_);
lean_inc(v_auxDeclNGen_521_);
lean_inc(v_ngen_520_);
lean_inc(v_nextMacroScope_519_);
lean_inc(v_env_518_);
lean_dec(v___x_517_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_536_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_530_ = l_Lean_Kernel_enableDiag(v_env_518_, v___y_516_);
v___x_531_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg___closed__5);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 5, v___x_531_);
lean_ctor_set(v___x_528_, 0, v___x_530_);
v___x_533_ = v___x_528_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_530_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_nextMacroScope_519_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v_ngen_520_);
lean_ctor_set(v_reuseFailAlloc_535_, 3, v_auxDeclNGen_521_);
lean_ctor_set(v_reuseFailAlloc_535_, 4, v_traceState_522_);
lean_ctor_set(v_reuseFailAlloc_535_, 5, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_535_, 6, v_recordedDeps_523_);
lean_ctor_set(v_reuseFailAlloc_535_, 7, v_messages_524_);
lean_ctor_set(v_reuseFailAlloc_535_, 8, v_infoState_525_);
lean_ctor_set(v_reuseFailAlloc_535_, 9, v_snapshotTasks_526_);
v___x_533_ = v_reuseFailAlloc_535_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_object* v___x_534_; 
v___x_534_ = lean_st_ref_put(v___y_445_, v___x_533_);
lean_inc_ref(v_inheritedTraceOptions_466_);
lean_inc(v_cancelTk_x3f_465_);
lean_inc(v_currMacroScope_464_);
lean_inc(v_quotContext_463_);
lean_inc(v_maxHeartbeats_462_);
lean_inc(v_initHeartbeats_461_);
lean_inc(v_openDecls_460_);
lean_inc(v_currNamespace_459_);
lean_inc_ref(v_fileMap_457_);
lean_inc_ref(v_fileName_456_);
v___y_470_ = v___y_514_;
v___y_471_ = v___y_515_;
v_fileName_472_ = v_fileName_456_;
v_fileMap_473_ = v_fileMap_457_;
v_currNamespace_474_ = v_currNamespace_459_;
v_openDecls_475_ = v_openDecls_460_;
v_initHeartbeats_476_ = v_initHeartbeats_461_;
v_maxHeartbeats_477_ = v_maxHeartbeats_462_;
v_quotContext_478_ = v_quotContext_463_;
v_currMacroScope_479_ = v_currMacroScope_464_;
v_cancelTk_x3f_480_ = v_cancelTk_x3f_465_;
v_inheritedTraceOptions_481_ = v_inheritedTraceOptions_466_;
v_currRecDepth_482_ = v_currRecDepth_451_;
v_ref_483_ = v_ref_452_;
v_suppressElabErrors_484_ = v_suppressElabErrors_453_;
v_checkDeprecated_485_ = v_checkDeprecated_454_;
v_isRecordingDeps_486_ = v_isRecordingDeps_455_;
v___y_487_ = v___y_445_;
goto v___jp_469_;
}
}
}
v___jp_538_:
{
if (v___y_540_ == 0)
{
v___y_514_ = v___y_539_;
v___y_515_ = v___y_541_;
v___y_516_ = v___y_542_;
goto v___jp_513_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_466_);
lean_inc(v_cancelTk_x3f_465_);
lean_inc(v_currMacroScope_464_);
lean_inc(v_quotContext_463_);
lean_inc(v_maxHeartbeats_462_);
lean_inc(v_initHeartbeats_461_);
lean_inc(v_openDecls_460_);
lean_inc(v_currNamespace_459_);
lean_inc_ref(v_fileMap_457_);
lean_inc_ref(v_fileName_456_);
v___y_470_ = v___y_539_;
v___y_471_ = v___y_541_;
v_fileName_472_ = v_fileName_456_;
v_fileMap_473_ = v_fileMap_457_;
v_currNamespace_474_ = v_currNamespace_459_;
v_openDecls_475_ = v_openDecls_460_;
v_initHeartbeats_476_ = v_initHeartbeats_461_;
v_maxHeartbeats_477_ = v_maxHeartbeats_462_;
v_quotContext_478_ = v_quotContext_463_;
v_currMacroScope_479_ = v_currMacroScope_464_;
v_cancelTk_x3f_480_ = v_cancelTk_x3f_465_;
v_inheritedTraceOptions_481_ = v_inheritedTraceOptions_466_;
v_currRecDepth_482_ = v_currRecDepth_451_;
v_ref_483_ = v_ref_452_;
v_suppressElabErrors_484_ = v_suppressElabErrors_453_;
v_checkDeprecated_485_ = v_checkDeprecated_454_;
v_isRecordingDeps_486_ = v_isRecordingDeps_455_;
v___y_487_ = v___y_445_;
goto v___jp_469_;
}
}
v___jp_544_:
{
uint16_t v___x_546_; lean_object* v___x_547_; lean_object* v_env_548_; uint8_t v___x_549_; uint16_t v___x_550_; uint16_t v___x_551_; uint16_t v___x_552_; uint8_t v___x_553_; 
v___x_546_ = l_Lean_OptionFlags_ofOptions(v___y_545_);
v___x_547_ = lean_st_ref_get(v___y_445_);
v_env_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc_ref(v_env_548_);
lean_dec(v___x_547_);
v___x_549_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_548_);
lean_dec_ref(v_env_548_);
v___x_550_ = 512;
v___x_551_ = lean_uint16_land(v___x_546_, v___x_550_);
v___x_552_ = 0;
v___x_553_ = lean_uint16_dec_eq(v___x_551_, v___x_552_);
if (v___x_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = 1;
v___y_539_ = v___x_546_;
v___y_540_ = v___x_549_;
v___y_541_ = v___y_545_;
v___y_542_ = v___x_554_;
goto v___jp_538_;
}
else
{
if (v___x_543_ == 0)
{
if (v___x_549_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_466_);
lean_inc(v_cancelTk_x3f_465_);
lean_inc(v_currMacroScope_464_);
lean_inc(v_quotContext_463_);
lean_inc(v_maxHeartbeats_462_);
lean_inc(v_initHeartbeats_461_);
lean_inc(v_openDecls_460_);
lean_inc(v_currNamespace_459_);
lean_inc_ref(v_fileMap_457_);
lean_inc_ref(v_fileName_456_);
v___y_470_ = v___x_546_;
v___y_471_ = v___y_545_;
v_fileName_472_ = v_fileName_456_;
v_fileMap_473_ = v_fileMap_457_;
v_currNamespace_474_ = v_currNamespace_459_;
v_openDecls_475_ = v_openDecls_460_;
v_initHeartbeats_476_ = v_initHeartbeats_461_;
v_maxHeartbeats_477_ = v_maxHeartbeats_462_;
v_quotContext_478_ = v_quotContext_463_;
v_currMacroScope_479_ = v_currMacroScope_464_;
v_cancelTk_x3f_480_ = v_cancelTk_x3f_465_;
v_inheritedTraceOptions_481_ = v_inheritedTraceOptions_466_;
v_currRecDepth_482_ = v_currRecDepth_451_;
v_ref_483_ = v_ref_452_;
v_suppressElabErrors_484_ = v_suppressElabErrors_453_;
v_checkDeprecated_485_ = v_checkDeprecated_454_;
v_isRecordingDeps_486_ = v_isRecordingDeps_455_;
v___y_487_ = v___y_445_;
goto v___jp_469_;
}
else
{
v___y_514_ = v___x_546_;
v___y_515_ = v___y_545_;
v___y_516_ = v___x_543_;
goto v___jp_513_;
}
}
else
{
v___y_539_ = v___x_546_;
v___y_540_ = v___x_549_;
v___y_541_ = v___y_545_;
v___y_542_ = v___x_543_;
goto v___jp_538_;
}
}
}
}
else
{
uint8_t v_tag_447_; 
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
v_tag_447_ = 0;
struct lean_results_1 _res = {v_b_436_, v_tag_447_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_a_557_ = _args[0];
lean_object* v_a_558_ = _args[1];
lean_object* v___x_559_ = _args[2];
lean_object* v___x_560_ = _args[3];
lean_object* v_as_561_ = _args[4];
lean_object* v_as_x27_562_ = _args[5];
lean_object* v_b_563_ = _args[6];
lean_object* v___y_564_ = _args[7];
lean_object* v___y_565_ = _args[8];
lean_object* v___y_566_ = _args[9];
lean_object* v___y_567_ = _args[10];
lean_object* v___y_568_ = _args[11];
lean_object* v___y_569_ = _args[12];
lean_object* v___y_570_ = _args[13];
lean_object* v___y_571_ = _args[14];
lean_object* v___y_572_ = _args[15];
lean_object* v___y_573_ = _args[16];
_start:
{
size_t v___x_47021__boxed_574_; size_t v___x_47022__boxed_575_; lean_object* v_res_576_; 
v___x_47021__boxed_574_ = lean_unbox_usize(v___x_559_);
lean_dec(v___x_559_);
v___x_47022__boxed_575_ = lean_unbox_usize(v___x_560_);
lean_dec(v___x_560_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg(v_a_557_, v_a_558_, v___x_47021__boxed_574_, v___x_47022__boxed_575_, v_as_561_, v_as_x27_562_, v_b_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_);
v_res_576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_576_, 0, _res.v0);
}
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec(v___y_564_);
lean_dec(v_as_x27_562_);
lean_dec(v_as_561_);
return v_res_576_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4(uint8_t v___y_577_, lean_object* v_a_578_, lean_object* v___f_579_, lean_object* v___f_580_, lean_object* v___f_581_, uint8_t v___x_582_, lean_object* v___x_583_, uint8_t v___x_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
switch(v___y_577_)
{
case 0:
{
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
return l_Lean_Meta_Grind_normLegacy(v_a_578_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
}
case 1:
{
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
return l_Lean_Meta_Grind_normSym___redArg(v_a_578_, v___y_586_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
}
case 2:
{
lean_object* v___y_599_; uint8_t v___y_600_; 
lean_inc_ref(v_a_578_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_normLegacy(v_a_578_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_599_ = _res.v0;
v___y_600_ = _res.v1;
}
if (v___y_600_ == 0)
{
lean_object* v___y_601_; uint8_t v___y_602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_normSym___redArg(v_a_578_, v___y_586_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v_expr_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
v_expr_603_ = lean_ctor_get(v___y_599_, 0);
lean_inc_ref(v_expr_603_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_expr_603_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
lean_object* v_expr_606_; lean_object* v___y_607_; uint8_t v___y_608_; 
v_expr_606_ = lean_ctor_get(v___y_601_, 0);
lean_inc_ref(v_expr_606_);
lean_dec(v___y_601_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_expr_606_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
size_t v___x_609_; size_t v___x_610_; uint8_t v___x_611_; 
v___x_609_ = lean_ptr_addr(v___y_604_);
v___x_610_ = lean_ptr_addr(v___y_607_);
v___x_611_ = lean_usize_dec_eq(v___x_609_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_633_; uint8_t v___y_634_; 
lean_dec(v___y_599_);
lean_inc(v___y_604_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v___y_604_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
if (v___y_634_ == 0)
{
lean_object* v___y_635_; uint8_t v___y_636_; 
lean_inc(v___y_607_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v___y_607_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v___x_637_ = l_Std_Format_defWidth;
lean_inc_n(v___x_583_, 3);
v___x_638_ = l_Std_Format_pretty(v___y_633_, v___x_637_, v___x_583_, v___x_583_);
v___x_639_ = l_Std_Format_pretty(v___y_635_, v___x_637_, v___x_583_, v___x_583_);
v___x_640_ = lean_string_dec_eq(v___x_638_, v___x_639_);
lean_dec_ref(v___x_639_);
lean_dec_ref(v___x_638_);
if (v___x_640_ == 0)
{
lean_object* v___y_641_; uint8_t v___y_642_; uint8_t v_tag_643_; 
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3(v___y_604_, v___y_607_, v___x_584_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
v_tag_643_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_643_};
return _res;
}
else
{
v___y_613_ = v___y_585_;
v___y_614_ = v___y_586_;
v___y_615_ = v___y_587_;
v___y_616_ = v___y_588_;
v___y_617_ = v___y_589_;
v___y_618_ = v___y_590_;
v___y_619_ = v___y_591_;
v___y_620_ = v___y_592_;
v___y_621_ = v___y_593_;
goto v___jp_612_;
}
}
else
{
uint8_t v_tag_644_; 
lean_dec(v___y_633_);
lean_dec(v___y_607_);
lean_dec(v___y_604_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
v_tag_644_ = 1;
struct lean_results_1 _res = {v___y_635_, v_tag_644_};
return _res;
}
}
else
{
uint8_t v_tag_645_; 
lean_dec(v___y_607_);
lean_dec(v___y_604_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
v_tag_645_ = 1;
struct lean_results_1 _res = {v___y_633_, v_tag_645_};
return _res;
}
v___jp_612_:
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v___x_622_ = lean_box(0);
v___x_623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_623_, 0, v___f_579_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
v___x_624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_624_, 0, v___f_580_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v___x_625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_625_, 0, v___f_581_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_box(0);
lean_inc(v___y_607_);
lean_inc(v___y_604_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg(v___y_604_, v___y_607_, v___x_609_, v___x_610_, v___x_625_, v___x_625_, v___x_626_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec_ref_known(v___x_625_, 2);
if (v___y_628_ == 0)
{
lean_object* v___y_629_; uint8_t v___y_630_; uint8_t v_tag_631_; 
lean_dec(v___y_627_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__3(v___y_604_, v___y_607_, v___x_582_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_631_};
return _res;
}
else
{
uint8_t v_tag_632_; 
lean_dec(v___y_607_);
lean_dec(v___y_604_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_632_};
return _res;
}
}
}
else
{
uint8_t v_tag_646_; 
lean_dec(v___y_607_);
lean_dec(v___y_604_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
v_tag_646_ = 0;
struct lean_results_1 _res = {v___y_599_, v_tag_646_};
return _res;
}
}
else
{
uint8_t v_tag_647_; 
lean_dec(v___y_604_);
lean_dec(v___y_599_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_647_};
return _res;
}
}
else
{
uint8_t v_tag_648_; 
lean_dec(v___y_601_);
lean_dec(v___y_599_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
v_tag_648_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_648_};
return _res;
}
}
else
{
lean_dec(v___y_599_);
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
struct lean_results_1 _res = {v___y_601_, v___y_602_};
return _res;
}
}
else
{
lean_dec(v___x_583_);
lean_dec_ref(v___f_581_);
lean_dec_ref(v___f_580_);
lean_dec_ref(v___f_579_);
lean_dec_ref(v_a_578_);
struct lean_results_1 _res = {v___y_599_, v___y_600_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4___boxed(lean_object** _args){
lean_object* v___y_649_ = _args[0];
lean_object* v_a_650_ = _args[1];
lean_object* v___f_651_ = _args[2];
lean_object* v___f_652_ = _args[3];
lean_object* v___f_653_ = _args[4];
lean_object* v___x_654_ = _args[5];
lean_object* v___x_655_ = _args[6];
lean_object* v___x_656_ = _args[7];
lean_object* v___y_657_ = _args[8];
lean_object* v___y_658_ = _args[9];
lean_object* v___y_659_ = _args[10];
lean_object* v___y_660_ = _args[11];
lean_object* v___y_661_ = _args[12];
lean_object* v___y_662_ = _args[13];
lean_object* v___y_663_ = _args[14];
lean_object* v___y_664_ = _args[15];
lean_object* v___y_665_ = _args[16];
lean_object* v___y_666_ = _args[17];
_start:
{
uint8_t v___y_47237__boxed_667_; uint8_t v___x_47242__boxed_668_; uint8_t v___x_47244__boxed_669_; lean_object* v_res_670_; 
v___y_47237__boxed_667_ = lean_unbox(v___y_649_);
v___x_47242__boxed_668_ = lean_unbox(v___x_654_);
v___x_47244__boxed_669_ = lean_unbox(v___x_656_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4(v___y_47237__boxed_667_, v_a_650_, v___f_651_, v___f_652_, v___f_653_, v___x_47242__boxed_668_, v___x_655_, v___x_47244__boxed_669_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v___y_665_);
lean_dec_ref(v___y_664_);
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
return v_res_670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5(lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v___y_683_; lean_object* v___y_686_; uint8_t v___y_687_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_673_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
uint8_t v___y_689_; uint8_t v_reducible_708_; 
v_reducible_708_ = lean_ctor_get_uint8(v___y_686_, sizeof(void*)*19 + 34);
lean_dec(v___y_686_);
if (v_reducible_708_ == 0)
{
uint8_t v___x_709_; 
v___x_709_ = 1;
v___y_689_ = v___x_709_;
goto v___jp_688_;
}
else
{
uint8_t v___x_710_; 
v___x_710_ = 2;
v___y_689_ = v___x_710_;
goto v___jp_688_;
}
v___jp_688_:
{
lean_object* v___x_690_; uint8_t v_transparency_691_; uint8_t v___x_692_; 
v___x_690_ = l_Lean_Meta_Context_config(v___y_677_);
v_transparency_691_ = lean_ctor_get_uint8(v___x_690_, 9);
lean_dec_ref(v___x_690_);
v___x_692_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_691_, v___y_689_);
if (v___x_692_ == 0)
{
lean_object* v_keyedConfig_693_; uint8_t v_trackZetaDelta_694_; lean_object* v_zetaDeltaSet_695_; lean_object* v_lctx_696_; lean_object* v_localInstances_697_; lean_object* v_defEqCtx_x3f_698_; lean_object* v_synthPendingDepth_699_; lean_object* v_customCanUnfoldPredicate_x3f_700_; uint8_t v_univApprox_701_; uint8_t v_inTypeClassResolution_702_; uint8_t v_cacheInferType_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v_keyedConfig_693_ = lean_ctor_get(v___y_677_, 0);
v_trackZetaDelta_694_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*7);
v_zetaDeltaSet_695_ = lean_ctor_get(v___y_677_, 1);
v_lctx_696_ = lean_ctor_get(v___y_677_, 2);
v_localInstances_697_ = lean_ctor_get(v___y_677_, 3);
v_defEqCtx_x3f_698_ = lean_ctor_get(v___y_677_, 4);
v_synthPendingDepth_699_ = lean_ctor_get(v___y_677_, 5);
v_customCanUnfoldPredicate_x3f_700_ = lean_ctor_get(v___y_677_, 6);
v_univApprox_701_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_702_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*7 + 2);
v_cacheInferType_703_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_693_);
v___x_704_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___y_689_, v_keyedConfig_693_);
lean_inc(v_customCanUnfoldPredicate_x3f_700_);
lean_inc(v_synthPendingDepth_699_);
lean_inc(v_defEqCtx_x3f_698_);
lean_inc_ref(v_localInstances_697_);
lean_inc_ref(v_lctx_696_);
lean_inc(v_zetaDeltaSet_695_);
v___x_705_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_705_, 0, v___x_704_);
lean_ctor_set(v___x_705_, 1, v_zetaDeltaSet_695_);
lean_ctor_set(v___x_705_, 2, v_lctx_696_);
lean_ctor_set(v___x_705_, 3, v_localInstances_697_);
lean_ctor_set(v___x_705_, 4, v_defEqCtx_x3f_698_);
lean_ctor_set(v___x_705_, 5, v_synthPendingDepth_699_);
lean_ctor_set(v___x_705_, 6, v_customCanUnfoldPredicate_x3f_700_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*7, v_trackZetaDelta_694_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*7 + 1, v_univApprox_701_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*7 + 2, v_inTypeClassResolution_702_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*7 + 3, v_cacheInferType_703_);
lean_inc(v___y_680_);
lean_inc_ref(v___y_679_);
lean_inc(v___y_678_);
lean_inc(v___y_676_);
lean_inc_ref(v___y_675_);
lean_inc(v___y_674_);
lean_inc_ref(v___y_673_);
lean_inc(v___y_672_);
v___x_706_ = lean_apply_10(v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___x_705_, v___y_678_, v___y_679_, v___y_680_, lean_box(0));
v___y_683_ = v___x_706_;
goto v___jp_682_;
}
else
{
lean_object* v___x_707_; 
lean_inc(v___y_680_);
lean_inc_ref(v___y_679_);
lean_inc(v___y_678_);
lean_inc_ref(v___y_677_);
lean_inc(v___y_676_);
lean_inc_ref(v___y_675_);
lean_inc(v___y_674_);
lean_inc_ref(v___y_673_);
lean_inc(v___y_672_);
v___x_707_ = lean_apply_10(v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, lean_box(0));
v___y_683_ = v___x_707_;
goto v___jp_682_;
}
}
}
else
{
uint8_t v_tag_711_; 
lean_dec_ref(v___y_671_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_711_};
return _res;
}
v___jp_682_:
{
if (lean_ptr_tag(v___y_683_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_683_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_683_);
lean_dec_ref(v___y_683_);
return _res;
}
else
{
lean_object* v_a_684_; uint8_t v_tag_685_; 
v_a_684_ = lean_ctor_get(v___y_683_, 0);
lean_inc(v_a_684_);
lean_dec_ref_known(v___y_683_, 1);
v_tag_685_ = 1;
struct lean_results_1 _res = {v_a_684_, v_tag_685_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5___boxed(lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_){
_start:
{
lean_object* v_res_723_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5(v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v_res_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_723_, 0, _res.v0);
}
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
return v_res_723_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6(lean_object* v___x_725_, lean_object* v___x_726_, uint8_t v___x_727_, lean_object* v___f_728_, lean_object* v___f_729_, lean_object* v___f_730_, lean_object* v___x_731_, uint8_t v___x_732_, lean_object* v_stx_733_, lean_object* v___x_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v___y_744_; uint8_t v___y_745_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabGrindConfig___redArg(v___x_725_, v___x_726_, v___x_727_, v___y_735_, v___y_737_, v___y_741_, v___y_742_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
uint8_t v___y_747_; lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_775_ = l_Lean_Syntax_getArg(v_stx_733_, v___x_734_);
v___x_776_ = l_Lean_Syntax_getOptional_x3f(v___x_775_);
lean_dec(v___x_775_);
if (!lean_is_scalar(v___x_776_))
{
lean_object* v_val_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v_val_778_ = lean_ctor_get(v___x_776_, 0);
lean_inc(v_val_778_);
lean_dec_ref_known(v___x_776_, 1);
v___x_779_ = l_Lean_Syntax_getArg(v_val_778_, v___x_731_);
lean_dec(v_val_778_);
v___x_780_ = l_Lean_Syntax_getAtomVal(v___x_779_);
lean_dec(v___x_779_);
v___x_781_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___closed__0));
v___x_782_ = lean_string_dec_eq(v___x_780_, v___x_781_);
lean_dec_ref(v___x_780_);
if (v___x_782_ == 0)
{
uint8_t v___x_783_; 
v___x_783_ = 2;
v___y_747_ = v___x_783_;
goto v___jp_746_;
}
else
{
uint8_t v___x_784_; 
v___x_784_ = 1;
v___y_747_ = v___x_784_;
goto v___jp_746_;
}
}
else
{
uint8_t v___x_777_; 
v___x_777_ = 0;
v___y_747_ = v___x_777_;
goto v___jp_746_;
}
v___jp_746_:
{
lean_object* v___y_748_; uint8_t v___y_749_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_736_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_object* v___y_750_; uint8_t v___y_751_; 
lean_inc(v___y_748_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_748_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v___y_752_; uint8_t v___y_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___y_757_; lean_object* v___f_758_; lean_object* v___y_759_; uint8_t v___y_760_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__1___redArg(v___y_750_, v___y_740_);
v___y_752_ = _res.v0;
v___y_753_ = _res.v1;
}
v___x_754_ = lean_box(v___y_747_);
v___x_755_ = lean_box(v___x_727_);
v___x_756_ = lean_box(v___x_732_);
lean_inc(v___y_752_);
v___y_757_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__4___boxed), 18, 8);
lean_closure_set(v___y_757_, 0, v___x_754_);
lean_closure_set(v___y_757_, 1, v___y_752_);
lean_closure_set(v___y_757_, 2, v___f_728_);
lean_closure_set(v___y_757_, 3, v___f_729_);
lean_closure_set(v___y_757_, 4, v___f_730_);
lean_closure_set(v___y_757_, 5, v___x_755_);
lean_closure_set(v___y_757_, 6, v___x_731_);
lean_closure_set(v___y_757_, 7, v___x_756_);
v___f_758_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__5___boxed), 11, 1);
lean_closure_set(v___f_758_, 0, v___y_757_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___y_744_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___y_762_; uint8_t v___y_763_; 
v___x_761_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_GrindM_run___redArg(v___f_758_, v___y_759_, v___x_761_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v___y_762_ = _res.v0;
v___y_763_ = _res.v1;
}
if (v___y_763_ == 0)
{
lean_object* v___y_764_; uint8_t v___y_765_; 
{
struct lean_results_1 _res = l_Lean_Meta_applySimpResultToTarget(v___y_748_, v___y_752_, v___y_762_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
lean_dec(v___y_752_);
if (v___y_765_ == 0)
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = lean_box(0);
v___x_767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_767_, 0, v___y_764_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_767_, v___y_736_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
}
else
{
uint8_t v_tag_770_; 
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_764_, v_tag_770_};
return _res;
}
}
else
{
uint8_t v_tag_771_; 
lean_dec(v___y_752_);
lean_dec(v___y_748_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_762_, v_tag_771_};
return _res;
}
}
else
{
uint8_t v_tag_772_; 
lean_dec_ref(v___f_758_);
lean_dec(v___y_752_);
lean_dec(v___y_748_);
v_tag_772_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_772_};
return _res;
}
}
else
{
uint8_t v_tag_773_; 
lean_dec(v___y_748_);
lean_dec(v___y_744_);
lean_dec(v___x_731_);
lean_dec_ref(v___f_730_);
lean_dec_ref(v___f_729_);
lean_dec_ref(v___f_728_);
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_773_};
return _res;
}
}
else
{
uint8_t v_tag_774_; 
lean_dec(v___y_744_);
lean_dec(v___x_731_);
lean_dec_ref(v___f_730_);
lean_dec_ref(v___f_729_);
lean_dec_ref(v___f_728_);
v_tag_774_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_774_};
return _res;
}
}
}
else
{
uint8_t v_tag_785_; 
lean_dec(v___x_731_);
lean_dec_ref(v___f_730_);
lean_dec_ref(v___f_729_);
lean_dec_ref(v___f_728_);
v_tag_785_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_785_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___boxed(lean_object** _args){
lean_object* v___x_786_ = _args[0];
lean_object* v___x_787_ = _args[1];
lean_object* v___x_788_ = _args[2];
lean_object* v___f_789_ = _args[3];
lean_object* v___f_790_ = _args[4];
lean_object* v___f_791_ = _args[5];
lean_object* v___x_792_ = _args[6];
lean_object* v___x_793_ = _args[7];
lean_object* v_stx_794_ = _args[8];
lean_object* v___x_795_ = _args[9];
lean_object* v___y_796_ = _args[10];
lean_object* v___y_797_ = _args[11];
lean_object* v___y_798_ = _args[12];
lean_object* v___y_799_ = _args[13];
lean_object* v___y_800_ = _args[14];
lean_object* v___y_801_ = _args[15];
lean_object* v___y_802_ = _args[16];
lean_object* v___y_803_ = _args[17];
lean_object* v___y_804_ = _args[18];
_start:
{
uint8_t v___x_47493__boxed_805_; uint8_t v___x_47498__boxed_806_; lean_object* v_res_807_; 
v___x_47493__boxed_805_ = lean_unbox(v___x_788_);
v___x_47498__boxed_806_ = lean_unbox(v___x_793_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6(v___x_786_, v___x_787_, v___x_47493__boxed_805_, v___f_789_, v___f_790_, v___f_791_, v___x_792_, v___x_47498__boxed_806_, v_stx_794_, v___x_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___x_795_);
lean_dec(v_stx_794_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm(lean_object* v_stx_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; uint8_t v___x_849_; lean_object* v___f_850_; lean_object* v___f_851_; lean_object* v___f_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___f_858_; 
v___x_846_ = lean_unsigned_to_nat(1u);
v___x_847_ = l_Lean_Syntax_getArg(v_stx_836_, v___x_846_);
v___x_848_ = 0;
v___x_849_ = 1;
v___f_850_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__0));
v___f_851_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__1));
v___f_852_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__2));
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = lean_unsigned_to_nat(2u);
v___x_855_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___closed__3));
v___x_856_ = lean_box(v___x_849_);
v___x_857_ = lean_box(v___x_848_);
v___f_858_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___lam__6___boxed), 19, 10);
lean_closure_set(v___f_858_, 0, v___x_847_);
lean_closure_set(v___f_858_, 1, v___x_855_);
lean_closure_set(v___f_858_, 2, v___x_856_);
lean_closure_set(v___f_858_, 3, v___f_852_);
lean_closure_set(v___f_858_, 4, v___f_851_);
lean_closure_set(v___f_858_, 5, v___f_850_);
lean_closure_set(v___f_858_, 6, v___x_853_);
lean_closure_set(v___f_858_, 7, v___x_857_);
lean_closure_set(v___f_858_, 8, v_stx_836_);
lean_closure_set(v___f_858_, 9, v___x_854_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_858_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___boxed(lean_object* v_stx_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_res_871_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm(v_stx_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v_a_869_);
lean_dec_ref(v_a_868_);
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
return v_res_871_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2(lean_object* v_00_u03b1_872_, lean_object* v_msg_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___redArg(v_msg_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2___boxed(lean_object* v_00_u03b1_881_, lean_object* v_msg_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v_res_888_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__2(v_00_u03b1_881_, v_msg_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
return v_res_888_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4(lean_object* v_a_889_, lean_object* v_a_890_, size_t v___x_891_, size_t v___x_892_, lean_object* v_as_893_, lean_object* v_as_x27_894_, lean_object* v_b_895_, lean_object* v_a_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___redArg(v_a_889_, v_a_890_, v___x_891_, v___x_892_, v_as_893_, v_as_x27_894_, v_b_895_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4___boxed(lean_object** _args){
lean_object* v_a_909_ = _args[0];
lean_object* v_a_910_ = _args[1];
lean_object* v___x_911_ = _args[2];
lean_object* v___x_912_ = _args[3];
lean_object* v_as_913_ = _args[4];
lean_object* v_as_x27_914_ = _args[5];
lean_object* v_b_915_ = _args[6];
lean_object* v_a_916_ = _args[7];
lean_object* v___y_917_ = _args[8];
lean_object* v___y_918_ = _args[9];
lean_object* v___y_919_ = _args[10];
lean_object* v___y_920_ = _args[11];
lean_object* v___y_921_ = _args[12];
lean_object* v___y_922_ = _args[13];
lean_object* v___y_923_ = _args[14];
lean_object* v___y_924_ = _args[15];
lean_object* v___y_925_ = _args[16];
lean_object* v___y_926_ = _args[17];
_start:
{
size_t v___x_47848__boxed_927_; size_t v___x_47849__boxed_928_; lean_object* v_res_929_; 
v___x_47848__boxed_927_ = lean_unbox_usize(v___x_911_);
lean_dec(v___x_911_);
v___x_47849__boxed_928_ = lean_unbox_usize(v___x_912_);
lean_dec(v___x_912_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4(v_a_909_, v_a_910_, v___x_47848__boxed_927_, v___x_47849__boxed_928_, v_as_913_, v_as_x27_914_, v_b_915_, v_a_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec(v_as_x27_914_);
lean_dec(v_as_913_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6(lean_object* v_a_930_, lean_object* v_a_931_, size_t v___x_932_, size_t v___x_933_, lean_object* v_as_934_, lean_object* v_as_x27_935_, lean_object* v_b_936_, lean_object* v_a_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___redArg(v_a_930_, v_a_931_, v___x_932_, v___x_933_, v_as_x27_935_, v_b_936_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6___boxed(lean_object** _args){
lean_object* v_a_950_ = _args[0];
lean_object* v_a_951_ = _args[1];
lean_object* v___x_952_ = _args[2];
lean_object* v___x_953_ = _args[3];
lean_object* v_as_954_ = _args[4];
lean_object* v_as_x27_955_ = _args[5];
lean_object* v_b_956_ = _args[6];
lean_object* v_a_957_ = _args[7];
lean_object* v___y_958_ = _args[8];
lean_object* v___y_959_ = _args[9];
lean_object* v___y_960_ = _args[10];
lean_object* v___y_961_ = _args[11];
lean_object* v___y_962_ = _args[12];
lean_object* v___y_963_ = _args[13];
lean_object* v___y_964_ = _args[14];
lean_object* v___y_965_ = _args[15];
lean_object* v___y_966_ = _args[16];
lean_object* v___y_967_ = _args[17];
_start:
{
size_t v___x_47899__boxed_968_; size_t v___x_47900__boxed_969_; lean_object* v_res_970_; 
v___x_47899__boxed_968_ = lean_unbox_usize(v___x_952_);
lean_dec(v___x_952_);
v___x_47900__boxed_969_ = lean_unbox_usize(v___x_953_);
lean_dec(v___x_953_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm_spec__4_spec__6(v_a_950_, v_a_951_, v___x_47899__boxed_968_, v___x_47900__boxed_969_, v_as_954_, v_as_x27_955_, v_b_956_, v_a_957_, v___y_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_970_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec(v_as_x27_955_);
lean_dec(v_as_954_);
return v_res_970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1(){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1019_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1020_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__4));
v___x_1021_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___closed__20));
v___x_1022_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1019_, v___x_1020_, v___x_1021_, v___x_1022_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___boxed(lean_object* v_a_1025_){
_start:
{
lean_object* v_res_1026_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1();
v_res_1026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1026_, 0, _res.v0);
}
return v_res_1026_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Config(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_NormSym(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Norm(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_NormSym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm___regBuiltin___private_Lean_Elab_Tactic_Grind_Norm_0__Lean_Elab_Tactic_evalGrindNorm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Grind_Norm(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Grind_Config(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_NormSym(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Grind_Norm(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_NormSym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Grind_Norm(builtin);
}
#ifdef __cplusplus
}
#endif
