// Lean compiler output
// Module: Lean.Meta.Tactic.Congr
// Imports: public import Lean.Meta.CongrTheorems public import Lean.Meta.Tactic.Assert public import Lean.Meta.Tactic.Refl public import Lean.Meta.Tactic.Assumption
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrSimp_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_eqOfHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHCongrWithArity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_MVarId_heqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_hrefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assumptionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_array_to_list(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrPre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congrPre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "h_congr_thm"};
static const lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 191, 7, 90, 105, 148, 138, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_congr_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_congr_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_congr_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_congr_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_congr_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_MVarId_congr_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_congr_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congr_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congr_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_congr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l_Lean_MVarId_congr_x3f___closed__0 = (const lean_object*)&l_Lean_MVarId_congr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_congr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_congr_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_object* l_Lean_MVarId_congr_x3f___closed__1 = (const lean_object*)&l_Lean_MVarId_congr_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_hcongr_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_MVarId_hcongr_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_hcongr_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_hcongr_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_hcongr_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_MVarId_hcongr_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_hcongr_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_congrImplies_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Internal error: Expected at least two goals after applying `"};
static const lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_congrImplies_x3f___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1;
static const lean_string_object l_Lean_MVarId_congrImplies_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "`, but unexpectedly found fewer"};
static const lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_congrImplies_x3f___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3;
static const lean_ctor_object l_Lean_MVarId_congrImplies_x3f___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_congrImplies_x3f___lam__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrImplies_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_congrImplies_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "implies_congr"};
static const lean_object* l_Lean_MVarId_congrImplies_x3f___closed__0 = (const lean_object*)&l_Lean_MVarId_congrImplies_x3f___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_congrImplies_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_congrImplies_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 71, 54, 187, 9, 73, 178, 153)}};
static const lean_object* l_Lean_MVarId_congrImplies_x3f___closed__1 = (const lean_object*)&l_Lean_MVarId_congrImplies_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrImplies_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congrImplies_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_congrCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Failed to apply congruence"};
static const lean_object* l_Lean_MVarId_congrCore___closed__0 = (const lean_object*)&l_Lean_MVarId_congrCore___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_congrCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_congrCore___closed__0_value)}};
static const lean_object* l_Lean_MVarId_congrCore___closed__1 = (const lean_object*)&l_Lean_MVarId_congrCore___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_congrCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_congrCore___closed__1_value)}};
static const lean_object* l_Lean_MVarId_congrCore___closed__2 = (const lean_object*)&l_Lean_MVarId_congrCore___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_congrCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_congrCore___closed__2_value)}};
static const lean_object* l_Lean_MVarId_congrCore___closed__3 = (const lean_object*)&l_Lean_MVarId_congrCore___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congrCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_MVarId_congrN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_congrN___closed__0 = (const lean_object*)&l_Lean_MVarId_congrN___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrN(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_congrN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrPre(lean_object* v_mvarId_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Lean_MVarId_heqOfEq(v_mvarId_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
uint8_t v___x_9_; lean_object* v___y_10_; uint8_t v___y_11_; 
v___x_9_ = 1;
lean_inc(v___y_7_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___y_7_, v___x_9_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec(v___y_10_);
lean_dec(v___y_7_);
v___x_12_ = lean_box(0);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = l_Lean_Exception_isInterrupt(v___y_10_);
if (v___x_14_ == 0)
{
uint8_t v___x_15_; 
lean_inc(v___y_10_);
v___x_15_ = l_Lean_Exception_isRuntime(v___y_10_);
if (v___x_15_ == 0)
{
lean_object* v___y_16_; uint8_t v___y_17_; 
lean_dec(v___y_10_);
lean_inc(v___y_7_);
{
struct lean_results_1 _res = l_Lean_MVarId_hrefl(v___y_7_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_16_ = _res.v0;
v___y_17_ = _res.v1;
}
if (v___y_17_ == 0)
{
lean_object* v___x_18_; uint8_t v_tag_19_; 
lean_dec(v___y_16_);
lean_dec(v___y_7_);
v___x_18_ = lean_box(0);
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
else
{
uint8_t v___x_20_; 
v___x_20_ = l_Lean_Exception_isInterrupt(v___y_16_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
lean_inc(v___y_16_);
v___x_21_ = l_Lean_Exception_isRuntime(v___y_16_);
if (v___x_21_ == 0)
{
lean_object* v___y_22_; uint8_t v___y_23_; 
lean_dec(v___y_16_);
lean_inc(v___y_7_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumptionCore(v___y_7_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_22_ = _res.v0;
v___y_23_ = _res.v1;
}
if (v___y_23_ == 0)
{
uint8_t v___x_24_; 
v___x_24_ = lean_unbox(v___y_22_);
lean_dec(v___y_22_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; uint8_t v_tag_26_; 
v___x_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_25_, 0, v___y_7_);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
else
{
lean_object* v___x_27_; uint8_t v_tag_28_; 
lean_dec(v___y_7_);
v___x_27_ = lean_box(0);
v_tag_28_ = 0;
struct lean_results_1 _res = {v___x_27_, v_tag_28_};
return _res;
}
}
else
{
uint8_t v_tag_29_; 
lean_dec(v___y_7_);
v_tag_29_ = 1;
struct lean_results_1 _res = {v___y_22_, v_tag_29_};
return _res;
}
}
else
{
uint8_t v_tag_30_; 
lean_dec(v___y_7_);
v_tag_30_ = 1;
struct lean_results_1 _res = {v___y_16_, v_tag_30_};
return _res;
}
}
else
{
uint8_t v_tag_31_; 
lean_dec(v___y_7_);
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_16_, v_tag_31_};
return _res;
}
}
}
else
{
uint8_t v_tag_32_; 
lean_dec(v___y_7_);
v_tag_32_ = 1;
struct lean_results_1 _res = {v___y_10_, v_tag_32_};
return _res;
}
}
else
{
uint8_t v_tag_33_; 
lean_dec(v___y_7_);
v_tag_33_ = 1;
struct lean_results_1 _res = {v___y_10_, v_tag_33_};
return _res;
}
}
}
else
{
uint8_t v_tag_34_; 
v_tag_34_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_34_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congrPre___boxed(lean_object* v_mvarId_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrPre(v_mvarId_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0(lean_object* v_fst_42_, lean_object* v_x_43_, lean_object* v_x_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
if (!lean_is_scalar(v_x_43_))
{
lean_object* v_head_52_; lean_object* v_tail_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_65_; 
v_head_52_ = lean_ctor_get(v_x_43_, 0);
v_tail_53_ = lean_ctor_get(v_x_43_, 1);
v_isSharedCheck_65_ = !lean_is_exclusive(v_x_43_);
if (v_isSharedCheck_65_ == 0)
{
v___x_55_ = v_x_43_;
v_isShared_56_ = v_isSharedCheck_65_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_tail_53_);
lean_inc(v_head_52_);
lean_dec(v_x_43_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_65_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___y_57_; uint8_t v___y_58_; 
lean_inc(v_fst_42_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v_head_52_, v_fst_42_, v___y_45_, v___y_46_, v___y_47_, v___y_48_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
if (v___y_58_ == 0)
{
lean_object* v___x_60_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v_x_44_);
lean_ctor_set(v___x_55_, 0, v___y_57_);
v___x_60_ = v___x_55_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___y_57_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_x_44_);
v___x_60_ = v_reuseFailAlloc_63_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
v_x_43_ = v_tail_53_;
v_x_44_ = v___x_60_;
goto _start;
}
}
else
{
uint8_t v_tag_64_; 
lean_del_object(v___x_55_);
lean_dec(v_tail_53_);
lean_dec(v_x_44_);
lean_dec(v_fst_42_);
v_tag_64_ = 1;
struct lean_results_1 _res = {v___y_57_, v_tag_64_};
return _res;
}
}
}
else
{
lean_object* v___x_50_; uint8_t v_tag_51_; 
lean_dec(v_fst_42_);
v___x_50_ = l_List_reverse___redArg(v_x_44_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0___boxed(lean_object* v_fst_66_, lean_object* v_x_67_, lean_object* v_x_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0(v_fst_66_, v_x_67_, v_x_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f(lean_object* v_mvarId_82_, lean_object* v_congrThm_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v___x_89_; lean_object* v___y_90_; uint8_t v___y_91_; 
v___x_89_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_89_, v_a_86_, v_a_87_);
v___y_90_ = _res.v0;
v___y_91_ = _res.v1;
}
if (v___y_91_ == 0)
{
lean_object* v_type_92_; lean_object* v_proof_93_; lean_object* v___y_94_; uint8_t v___y_95_; 
v_type_92_ = lean_ctor_get(v_congrThm_83_, 0);
lean_inc_ref(v_type_92_);
v_proof_93_ = lean_ctor_get(v_congrThm_83_, 1);
lean_inc_ref(v_proof_93_);
lean_dec_ref(v_congrThm_83_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_82_, v___y_90_, v_type_92_, v_proof_93_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
if (v___y_95_ == 0)
{
uint8_t v___x_96_; lean_object* v___y_97_; uint8_t v___y_98_; 
v___x_96_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_94_, v___x_96_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
v___y_97_ = _res.v0;
v___y_98_ = _res.v1;
}
if (v___y_98_ == 0)
{
lean_object* v_fst_99_; lean_object* v_snd_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___y_104_; uint8_t v___y_105_; 
v_fst_99_ = lean_ctor_get(v___y_97_, 0);
lean_inc_n(v_fst_99_, 2);
v_snd_100_ = lean_ctor_get(v___y_97_, 1);
lean_inc(v_snd_100_);
lean_dec(v___y_97_);
v___x_101_ = l_Lean_mkFVar(v_fst_99_);
v___x_102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___closed__2));
v___x_103_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_snd_100_, v___x_101_, v___x_102_, v___x_103_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
lean_object* v___x_106_; 
v___x_106_ = lean_box(0);
return l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f_spec__0(v_fst_99_, v___y_104_, v___x_106_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
}
else
{
lean_dec(v_fst_99_);
struct lean_results_1 _res = {v___y_104_, v___y_105_};
return _res;
}
}
else
{
uint8_t v_tag_109_; 
v_tag_109_ = 1;
struct lean_results_1 _res = {v___y_97_, v_tag_109_};
return _res;
}
}
else
{
uint8_t v_tag_110_; 
v_tag_110_ = 1;
struct lean_results_1 _res = {v___y_94_, v_tag_110_};
return _res;
}
}
else
{
uint8_t v_tag_111_; 
lean_dec_ref(v_congrThm_83_);
lean_dec(v_mvarId_82_);
v_tag_111_ = 1;
struct lean_results_1 _res = {v___y_90_, v_tag_111_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f___boxed(lean_object* v_mvarId_112_, lean_object* v_congrThm_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f(v_mvarId_112_, v_congrThm_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v_a_117_);
lean_dec_ref(v_a_116_);
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(lean_object* v_mvarId_120_, lean_object* v_x_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v___y_127_; uint8_t v___y_128_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_120_, v_x_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
if (v___y_128_ == 0)
{
uint8_t v_tag_129_; 
v_tag_129_ = 0;
struct lean_results_1 _res = {v___y_127_, v_tag_129_};
return _res;
}
else
{
uint8_t v_tag_130_; 
v_tag_130_ = 1;
struct lean_results_1 _res = {v___y_127_, v_tag_130_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg___boxed(lean_object* v_mvarId_131_, lean_object* v_x_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(v_mvarId_131_, v_x_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1(lean_object* v_00_u03b1_139_, lean_object* v_mvarId_140_, lean_object* v_x_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(v_mvarId_140_, v_x_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___boxed(lean_object* v_00_u03b1_149_, lean_object* v_mvarId_150_, lean_object* v_x_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1(v_00_u03b1_149_, v_mvarId_150_, v_x_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congr_x3f___lam__0(lean_object* v_mvarId_161_, lean_object* v___x_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v___y_168_; uint8_t v___y_169_; 
lean_inc(v_mvarId_161_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_161_, v___x_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
if (v___y_169_ == 0)
{
lean_object* v___y_170_; uint8_t v___y_171_; 
lean_dec(v___y_168_);
lean_inc(v_mvarId_161_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_161_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_172_ = ((lean_object*)(l_Lean_MVarId_congr_x3f___lam__0___closed__1));
v___x_173_ = lean_unsigned_to_nat(3u);
v___x_174_ = l_Lean_Expr_isAppOfArity(v___y_170_, v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; uint8_t v_tag_176_; 
lean_dec(v___y_170_);
lean_dec(v_mvarId_161_);
v___x_175_ = lean_box(0);
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
else
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_177_ = l_Lean_Expr_appFn_x21(v___y_170_);
lean_dec(v___y_170_);
v___x_178_ = l_Lean_Expr_appArg_x21(v___x_177_);
lean_dec_ref(v___x_177_);
v___x_179_ = l_Lean_Expr_cleanupAnnotations(v___x_178_);
lean_dec_ref(v___x_178_);
v___x_180_ = l_Lean_Expr_isApp(v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; uint8_t v_tag_182_; 
lean_dec_ref(v___x_179_);
lean_dec(v_mvarId_161_);
v___x_181_ = lean_box(0);
v_tag_182_ = 0;
struct lean_results_1 _res = {v___x_181_, v_tag_182_};
return _res;
}
else
{
lean_object* v___x_183_; uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___y_187_; uint8_t v___y_188_; 
v___x_183_ = l_Lean_Expr_getAppFn(v___x_179_);
v___x_184_ = 0;
v___x_185_ = l_Lean_Expr_getAppNumArgs(v___x_179_);
lean_dec_ref(v___x_179_);
v___x_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimp_x3f(v___x_183_, v___x_184_, v___x_186_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_187_ = _res.v0;
v___y_188_ = _res.v1;
}
if (v___y_188_ == 0)
{
if (lean_obj_tag(v___y_187_) == 1)
{
lean_object* v_val_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_200_; 
v_val_189_ = lean_ctor_get(v___y_187_, 0);
v_isSharedCheck_200_ = !lean_is_exclusive(v___y_187_);
if (v_isSharedCheck_200_ == 0)
{
v___x_191_ = v___y_187_;
v_isShared_192_ = v_isSharedCheck_200_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_val_189_);
lean_dec(v___y_187_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_200_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f(v_mvarId_161_, v_val_189_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
lean_object* v___x_196_; 
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 0, v___y_193_);
v___x_196_ = v___x_191_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___y_193_);
v___x_196_ = v_reuseFailAlloc_198_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
uint8_t v_tag_197_; 
v_tag_197_ = 0;
struct lean_results_1 _res = {v___x_196_, v_tag_197_};
return _res;
}
}
else
{
uint8_t v_tag_199_; 
lean_del_object(v___x_191_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_199_};
return _res;
}
}
}
else
{
lean_object* v___x_201_; uint8_t v_tag_202_; 
lean_dec(v___y_187_);
lean_dec(v_mvarId_161_);
v___x_201_ = lean_box(0);
v_tag_202_ = 0;
struct lean_results_1 _res = {v___x_201_, v_tag_202_};
return _res;
}
}
else
{
uint8_t v_tag_203_; 
lean_dec(v_mvarId_161_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_187_, v_tag_203_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_204_; 
lean_dec(v_mvarId_161_);
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_170_, v_tag_204_};
return _res;
}
}
else
{
uint8_t v_tag_205_; 
lean_dec(v_mvarId_161_);
v_tag_205_ = 1;
struct lean_results_1 _res = {v___y_168_, v_tag_205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congr_x3f___lam__0___boxed(lean_object* v_mvarId_206_, lean_object* v___x_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congr_x3f___lam__0(v_mvarId_206_, v___x_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg(lean_object* v_x_x3f_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v___y_220_; uint8_t v___y_221_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_216_, v___y_218_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v_a_223_; lean_object* v___x_232_; 
lean_inc(v___y_218_);
lean_inc_ref(v___y_217_);
lean_inc(v___y_216_);
lean_inc_ref(v___y_215_);
v___x_232_ = lean_apply_5(v_x_x3f_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, lean_box(0));
if (lean_ptr_tag(v___x_232_) == 0)
{
lean_object* v_a_233_; 
v_a_233_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_233_);
if (!lean_is_scalar(v_a_233_))
{
lean_dec_ref_known(v_a_233_, 1);
lean_dec(v___y_220_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_232_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_232_);
lean_dec_ref(v___x_232_);
return _res;
}
else
{
lean_object* v___y_234_; uint8_t v___y_235_; 
lean_dec_ref_known(v___x_232_, 1);
lean_inc(v___y_220_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_220_, v___y_216_, v___y_218_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
uint8_t v_tag_236_; 
lean_dec(v___y_234_);
lean_dec(v___y_220_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v_a_233_, v_tag_236_};
return _res;
}
else
{
v_a_223_ = v___y_234_;
goto v___jp_222_;
}
}
}
else
{
lean_object* v_a_237_; 
v_a_237_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_237_);
lean_dec_ref_known(v___x_232_, 1);
v_a_223_ = v_a_237_;
goto v___jp_222_;
}
v___jp_222_:
{
uint8_t v___x_224_; 
v___x_224_ = l_Lean_Exception_isInterrupt(v_a_223_);
if (v___x_224_ == 0)
{
uint8_t v___x_225_; 
lean_inc_ref(v_a_223_);
v___x_225_ = l_Lean_Exception_isRuntime(v_a_223_);
if (v___x_225_ == 0)
{
lean_object* v___y_226_; uint8_t v___y_227_; 
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_220_, v___y_216_, v___y_218_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
uint8_t v_tag_228_; 
lean_dec(v___y_226_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v_a_223_, v_tag_228_};
return _res;
}
else
{
uint8_t v_tag_229_; 
lean_dec_ref(v_a_223_);
v_tag_229_ = 1;
struct lean_results_1 _res = {v___y_226_, v_tag_229_};
return _res;
}
}
else
{
uint8_t v_tag_230_; 
lean_dec(v___y_220_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v_a_223_, v_tag_230_};
return _res;
}
}
else
{
uint8_t v_tag_231_; 
lean_dec(v___y_220_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v_a_223_, v_tag_231_};
return _res;
}
}
}
else
{
uint8_t v_tag_238_; 
lean_dec_ref(v_x_x3f_214_);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_238_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_x3f_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg(v_x_x3f_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
return v_res_245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg(lean_object* v_x_x3f_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v___y_252_; uint8_t v___y_253_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg(v_x_x3f_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
struct lean_results_1 _res = {v___y_252_, v___y_253_};
return _res;
}
else
{
uint8_t v___x_254_; 
v___x_254_ = l_Lean_Exception_isInterrupt(v___y_252_);
if (v___x_254_ == 0)
{
uint8_t v___x_255_; 
lean_inc(v___y_252_);
v___x_255_ = l_Lean_Exception_isRuntime(v___y_252_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; uint8_t v_tag_257_; 
lean_dec(v___y_252_);
v___x_256_ = lean_box(0);
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_252_, v___y_253_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_252_, v___y_253_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg___boxed(lean_object* v_x_x3f_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg(v_x_x3f_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0(lean_object* v_00_u03b1_265_, lean_object* v_x_x3f_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
return l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg(v_x_x3f_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___boxed(lean_object* v_00_u03b1_274_, lean_object* v_x_x3f_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
lean_object* v_res_281_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0(v_00_u03b1_274_, v_x_x3f_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
return v_res_281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congr_x3f(lean_object* v_mvarId_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___x_291_; lean_object* v___f_292_; lean_object* v___x_293_; 
v___x_291_ = ((lean_object*)(l_Lean_MVarId_congr_x3f___closed__1));
lean_inc(v_mvarId_285_);
v___f_292_ = lean_alloc_closure((void*)(l_Lean_MVarId_congr_x3f___lam__0___boxed), 7, 2);
lean_closure_set(v___f_292_, 0, v_mvarId_285_);
lean_closure_set(v___f_292_, 1, v___x_291_);
v___x_293_ = lean_alloc_closure((void*)(l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___boxed), 7, 2);
lean_closure_set(v___x_293_, 0, lean_box(0));
lean_closure_set(v___x_293_, 1, v___f_292_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(v_mvarId_285_, v___x_293_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congr_x3f___boxed(lean_object* v_mvarId_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congr_x3f(v_mvarId_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_);
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
return v_res_302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0(lean_object* v_00_u03b1_303_, lean_object* v_x_x3f_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
return l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___redArg(v_x_x3f_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_312_, lean_object* v_x_x3f_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v_res_319_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSome_x3f___at___00Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0_spec__0(v_00_u03b1_312_, v_x_x3f_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_);
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
return v_res_319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f___lam__0(lean_object* v_a_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v___y_329_; uint8_t v___y_330_; 
lean_inc(v_a_323_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_a_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_331_ = ((lean_object*)(l_Lean_MVarId_hcongr_x3f___lam__0___closed__1));
v___x_332_ = lean_unsigned_to_nat(4u);
v___x_333_ = l_Lean_Expr_isAppOfArity(v___y_329_, v___x_331_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; uint8_t v_tag_335_; 
lean_dec(v___y_329_);
lean_dec(v_a_323_);
v___x_334_ = lean_box(0);
v_tag_335_ = 0;
struct lean_results_1 _res = {v___x_334_, v_tag_335_};
return _res;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; 
v___x_336_ = l_Lean_Expr_appFn_x21(v___y_329_);
lean_dec(v___y_329_);
v___x_337_ = l_Lean_Expr_appFn_x21(v___x_336_);
lean_dec_ref(v___x_336_);
v___x_338_ = l_Lean_Expr_appArg_x21(v___x_337_);
lean_dec_ref(v___x_337_);
v___x_339_ = l_Lean_Expr_cleanupAnnotations(v___x_338_);
lean_dec_ref(v___x_338_);
v___x_340_ = l_Lean_Expr_isApp(v___x_339_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; uint8_t v_tag_342_; 
lean_dec_ref(v___x_339_);
lean_dec(v_a_323_);
v___x_341_ = lean_box(0);
v_tag_342_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_342_};
return _res;
}
else
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_343_ = l_Lean_Expr_getAppFn(v___x_339_);
v___x_344_ = l_Lean_Expr_getAppNumArgs(v___x_339_);
lean_dec_ref(v___x_339_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity(v___x_343_, v___x_344_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___y_347_; uint8_t v___y_348_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_applyCongrThm_x3f(v_a_323_, v___y_345_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_object* v___x_349_; uint8_t v_tag_350_; 
v___x_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_349_, 0, v___y_347_);
v_tag_350_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
else
{
uint8_t v_tag_351_; 
v_tag_351_ = 1;
struct lean_results_1 _res = {v___y_347_, v_tag_351_};
return _res;
}
}
else
{
uint8_t v_tag_352_; 
lean_dec(v_a_323_);
v_tag_352_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_352_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_353_; 
lean_dec(v_a_323_);
v_tag_353_ = 1;
struct lean_results_1 _res = {v___y_329_, v_tag_353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___lam__0___boxed(lean_object* v_a_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hcongr_x3f___lam__0(v_a_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f___lam__1(lean_object* v_mvarId_361_, lean_object* v___x_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v___y_368_; uint8_t v___y_369_; 
lean_inc(v_mvarId_361_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_361_, v___x_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v___y_368_ = _res.v0;
v___y_369_ = _res.v1;
}
if (v___y_369_ == 0)
{
lean_object* v___y_370_; uint8_t v___y_371_; 
lean_dec(v___y_368_);
{
struct lean_results_1 _res = l_Lean_MVarId_eqOfHEq(v_mvarId_361_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
lean_object* v___f_372_; 
lean_inc(v___y_370_);
v___f_372_ = lean_alloc_closure((void*)(l_Lean_MVarId_hcongr_x3f___lam__0___boxed), 6, 1);
lean_closure_set(v___f_372_, 0, v___y_370_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_congr_x3f_spec__1___redArg(v___y_370_, v___f_372_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
}
else
{
uint8_t v_tag_375_; 
v_tag_375_ = 1;
struct lean_results_1 _res = {v___y_370_, v_tag_375_};
return _res;
}
}
else
{
uint8_t v_tag_376_; 
lean_dec(v_mvarId_361_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_368_, v_tag_376_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___lam__1___boxed(lean_object* v_mvarId_377_, lean_object* v___x_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hcongr_x3f___lam__1(v_mvarId_377_, v___x_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hcongr_x3f(lean_object* v_mvarId_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v___x_391_; lean_object* v___f_392_; 
v___x_391_ = ((lean_object*)(l_Lean_MVarId_congr_x3f___closed__1));
v___f_392_ = lean_alloc_closure((void*)(l_Lean_MVarId_hcongr_x3f___lam__1___boxed), 7, 2);
lean_closure_set(v___f_392_, 0, v_mvarId_385_);
lean_closure_set(v___f_392_, 1, v___x_391_);
return l_Lean_commitWhenSomeNoEx_x3f___at___00Lean_MVarId_congr_x3f_spec__0___redArg(v___f_392_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hcongr_x3f___boxed(lean_object* v_mvarId_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hcongr_x3f(v_mvarId_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(lean_object* v_x_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v___y_408_; uint8_t v___y_409_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_404_, v___y_406_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
lean_object* v___x_410_; 
lean_inc(v___y_406_);
lean_inc_ref(v___y_405_);
lean_inc(v___y_404_);
lean_inc_ref(v___y_403_);
v___x_410_ = lean_apply_5(v_x_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, lean_box(0));
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_419_; 
lean_dec(v___y_408_);
v_a_411_ = lean_ctor_get(v___x_410_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_410_);
if (v_isSharedCheck_419_ == 0)
{
v___x_413_ = v___x_410_;
v_isShared_414_ = v_isSharedCheck_419_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_a_411_);
lean_dec(v___x_410_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_419_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_416_; 
if (v_isShared_414_ == 0)
{
lean_ctor_set_tag(v___x_413_, 1);
v___x_416_ = v___x_413_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_a_411_);
v___x_416_ = v_reuseFailAlloc_418_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
uint8_t v_tag_417_; 
v_tag_417_ = 0;
struct lean_results_1 _res = {v___x_416_, v_tag_417_};
return _res;
}
}
}
else
{
lean_object* v_a_420_; uint8_t v___x_421_; 
v_a_420_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_420_);
lean_dec_ref_known(v___x_410_, 1);
v___x_421_ = l_Lean_Exception_isInterrupt(v_a_420_);
if (v___x_421_ == 0)
{
uint8_t v___x_422_; 
lean_inc(v_a_420_);
v___x_422_ = l_Lean_Exception_isRuntime(v_a_420_);
if (v___x_422_ == 0)
{
lean_object* v___y_423_; uint8_t v___y_424_; 
lean_dec(v_a_420_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_408_, v___y_404_, v___y_406_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
lean_object* v___x_425_; uint8_t v_tag_426_; 
lean_dec(v___y_423_);
v___x_425_ = lean_box(0);
v_tag_426_ = 0;
struct lean_results_1 _res = {v___x_425_, v_tag_426_};
return _res;
}
else
{
uint8_t v_tag_427_; 
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_427_};
return _res;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec(v___y_408_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v_a_420_, v_tag_428_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
lean_dec(v___y_408_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v_a_420_, v_tag_429_};
return _res;
}
}
}
else
{
uint8_t v_tag_430_; 
lean_dec_ref(v_x_402_);
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg___boxed(lean_object* v_x_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v_res_437_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(v_x_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1(lean_object* v_00_u03b1_438_, lean_object* v_x_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(v_x_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___boxed(lean_object* v_00_u03b1_447_, lean_object* v_x_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1(v_00_u03b1_447_, v_x_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0(lean_object* v_msgData_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v___x_461_; lean_object* v_env_462_; uint8_t v___x_463_; lean_object* v_env_464_; lean_object* v___x_465_; lean_object* v_toCold_466_; lean_object* v_mctx_467_; lean_object* v_lctx_468_; lean_object* v_options_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v_tag_472_; 
v___x_461_ = lean_st_ref_get(v___y_459_);
v_env_462_ = lean_ctor_get(v___x_461_, 0);
lean_inc_ref(v_env_462_);
lean_dec(v___x_461_);
v___x_463_ = 0;
v_env_464_ = l_Lean_Environment_setRecordingDeps(v_env_462_, v___x_463_);
v___x_465_ = lean_st_ref_get(v___y_457_);
v_toCold_466_ = lean_ctor_get(v___y_458_, 0);
v_mctx_467_ = lean_ctor_get(v___x_465_, 0);
lean_inc_ref(v_mctx_467_);
lean_dec(v___x_465_);
v_lctx_468_ = lean_ctor_get(v___y_456_, 2);
v_options_469_ = lean_ctor_get(v_toCold_466_, 2);
lean_inc_ref(v_options_469_);
lean_inc_ref(v_lctx_468_);
v___x_470_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_470_, 0, v_env_464_);
lean_ctor_set(v___x_470_, 1, v_mctx_467_);
lean_ctor_set(v___x_470_, 2, v_lctx_468_);
lean_ctor_set(v___x_470_, 3, v_options_469_);
v___x_471_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v_msgData_455_);
v_tag_472_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_472_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0___boxed(lean_object* v_msgData_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v_res_479_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0(v_msgData_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_);
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg(lean_object* v_msg_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_ref_486_; lean_object* v___y_487_; uint8_t v___y_488_; lean_object* v___x_489_; uint8_t v_tag_490_; 
v_ref_486_ = lean_ctor_get(v___y_483_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0_spec__0(v_msg_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
lean_inc(v_ref_486_);
v___x_489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_489_, 0, v_ref_486_);
lean_ctor_set(v___x_489_, 1, v___y_487_);
v_tag_490_ = 1;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg___boxed(lean_object* v_msg_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg(v_msg_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
return v_res_497_;
}
}
static lean_object* _init_l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = ((lean_object*)(l_Lean_MVarId_congrImplies_x3f___lam__0___closed__0));
v___x_500_ = l_Lean_stringToMessageData(v___x_499_);
return v___x_500_;
}
}
static lean_object* _init_l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = ((lean_object*)(l_Lean_MVarId_congrImplies_x3f___lam__0___closed__2));
v___x_503_ = l_Lean_stringToMessageData(v___x_502_);
return v___x_503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrImplies_x3f___lam__0(lean_object* v___x_508_, lean_object* v_mvarId_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
lean_object* v___y_515_; uint8_t v___y_516_; 
lean_inc(v___x_508_);
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___x_508_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
uint8_t v___x_517_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___y_532_; uint8_t v___y_533_; 
v___x_517_ = 0;
v___x_530_ = ((lean_object*)(l_Lean_MVarId_congrImplies_x3f___lam__0___closed__4));
v___x_531_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_509_, v___y_515_, v___x_530_, v___x_531_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v___y_532_ = _res.v0;
v___y_533_ = _res.v1;
}
if (v___y_533_ == 0)
{
if (lean_obj_tag(v___y_532_) == 1)
{
lean_object* v_tail_534_; 
v_tail_534_ = lean_ctor_get(v___y_532_, 1);
lean_inc(v_tail_534_);
if (lean_obj_tag(v_tail_534_) == 1)
{
lean_object* v_head_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_553_; 
lean_dec(v___x_508_);
v_head_535_ = lean_ctor_get(v___y_532_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___y_532_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; 
v_unused_554_ = lean_ctor_get(v___y_532_, 1);
lean_dec(v_unused_554_);
v___x_537_ = v___y_532_;
v_isShared_538_ = v_isSharedCheck_553_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_head_535_);
lean_dec(v___y_532_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_553_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v_head_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_551_; 
v_head_539_ = lean_ctor_get(v_tail_534_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v_tail_534_);
if (v_isSharedCheck_551_ == 0)
{
lean_object* v_unused_552_; 
v_unused_552_ = lean_ctor_get(v_tail_534_, 1);
lean_dec(v_unused_552_);
v___x_541_ = v_tail_534_;
v_isShared_542_ = v_isSharedCheck_551_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_head_539_);
lean_dec(v_tail_534_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_551_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_543_ = lean_box(0);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 1, v___x_543_);
v___x_545_ = v___x_541_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_head_539_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v___x_543_);
v___x_545_ = v_reuseFailAlloc_550_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 1, v___x_545_);
v___x_547_ = v___x_537_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_head_535_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v___x_545_);
v___x_547_ = v_reuseFailAlloc_549_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
uint8_t v_tag_548_; 
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_547_, v_tag_548_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_tail_534_);
lean_dec_ref_known(v___y_532_, 2);
v___y_519_ = v___y_510_;
v___y_520_ = v___y_511_;
v___y_521_ = v___y_512_;
v___y_522_ = v___y_513_;
goto v___jp_518_;
}
}
else
{
lean_dec(v___y_532_);
v___y_519_ = v___y_510_;
v___y_520_ = v___y_511_;
v___y_521_ = v___y_512_;
v___y_522_ = v___y_513_;
goto v___jp_518_;
}
}
else
{
lean_dec(v___x_508_);
struct lean_results_1 _res = {v___y_532_, v___y_533_};
return _res;
}
v___jp_518_:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_523_ = lean_obj_once(&l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1, &l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1_once, _init_l_Lean_MVarId_congrImplies_x3f___lam__0___closed__1);
v___x_524_ = l_Lean_MessageData_ofConstName(v___x_508_, v___x_517_);
v___x_525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_523_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
v___x_526_ = lean_obj_once(&l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3, &l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3_once, _init_l_Lean_MVarId_congrImplies_x3f___lam__0___closed__3);
v___x_527_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_525_);
lean_ctor_set(v___x_527_, 1, v___x_526_);
return l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg(v___x_527_, v___y_519_, v___y_520_, v___y_521_, v___y_522_);
}
}
else
{
uint8_t v_tag_555_; 
lean_dec(v_mvarId_509_);
lean_dec(v___x_508_);
v_tag_555_ = 1;
struct lean_results_1 _res = {v___y_515_, v_tag_555_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congrImplies_x3f___lam__0___boxed(lean_object* v___x_556_, lean_object* v_mvarId_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_res_563_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrImplies_x3f___lam__0(v___x_556_, v_mvarId_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v_res_563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_563_, 0, _res.v0);
}
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
return v_res_563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrImplies_x3f(lean_object* v_mvarId_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
lean_object* v___x_573_; lean_object* v___f_574_; 
v___x_573_ = ((lean_object*)(l_Lean_MVarId_congrImplies_x3f___closed__1));
v___f_574_ = lean_alloc_closure((void*)(l_Lean_MVarId_congrImplies_x3f___lam__0___boxed), 7, 2);
lean_closure_set(v___f_574_, 0, v___x_573_);
lean_closure_set(v___f_574_, 1, v_mvarId_567_);
return l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(v___f_574_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congrImplies_x3f___boxed(lean_object* v_mvarId_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrImplies_x3f(v_mvarId_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v_a_581_);
lean_dec_ref(v_a_580_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0(lean_object* v_00_u03b1_584_, lean_object* v_msg_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
return l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___redArg(v_msg_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0___boxed(lean_object* v_00_u03b1_593_, lean_object* v_msg_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
lean_object* v_res_600_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_congrImplies_x3f_spec__0(v_00_u03b1_593_, v_msg_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_);
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrCore(lean_object* v_mvarId_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___y_614_; uint8_t v___y_615_; 
lean_inc(v_mvarId_608_);
{
struct lean_results_1 _res = l_Lean_MVarId_congr_x3f(v_mvarId_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
if (v___y_615_ == 0)
{
if (lean_obj_tag(v___y_614_) == 1)
{
lean_object* v_val_616_; uint8_t v_tag_617_; 
lean_dec(v_mvarId_608_);
v_val_616_ = lean_ctor_get(v___y_614_, 0);
lean_inc(v_val_616_);
lean_dec_ref_known(v___y_614_, 1);
v_tag_617_ = 0;
struct lean_results_1 _res = {v_val_616_, v_tag_617_};
return _res;
}
else
{
lean_object* v___y_618_; uint8_t v___y_619_; 
lean_dec(v___y_614_);
lean_inc(v_mvarId_608_);
{
struct lean_results_1 _res = l_Lean_MVarId_hcongr_x3f(v_mvarId_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
if (v___y_619_ == 0)
{
if (lean_obj_tag(v___y_618_) == 1)
{
lean_object* v_val_620_; uint8_t v_tag_621_; 
lean_dec(v_mvarId_608_);
v_val_620_ = lean_ctor_get(v___y_618_, 0);
lean_inc(v_val_620_);
lean_dec_ref_known(v___y_618_, 1);
v_tag_621_ = 0;
struct lean_results_1 _res = {v_val_620_, v_tag_621_};
return _res;
}
else
{
lean_object* v___y_622_; uint8_t v___y_623_; 
lean_dec(v___y_618_);
lean_inc(v_mvarId_608_);
{
struct lean_results_1 _res = l_Lean_MVarId_congrImplies_x3f(v_mvarId_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
if (lean_obj_tag(v___y_622_) == 1)
{
lean_object* v_val_624_; uint8_t v_tag_625_; 
lean_dec(v_mvarId_608_);
v_val_624_ = lean_ctor_get(v___y_622_, 0);
lean_inc(v_val_624_);
lean_dec_ref_known(v___y_622_, 1);
v_tag_625_ = 0;
struct lean_results_1 _res = {v_val_624_, v_tag_625_};
return _res;
}
else
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
lean_dec(v___y_622_);
v___x_626_ = ((lean_object*)(l_Lean_MVarId_congr_x3f___closed__1));
v___x_627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_627_, 0, v_mvarId_608_);
v___x_628_ = ((lean_object*)(l_Lean_MVarId_congrCore___closed__3));
return l_Lean_Meta_throwTacticEx___redArg(v___x_626_, v___x_627_, v___x_628_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
}
}
else
{
uint8_t v_tag_631_; 
lean_dec(v_mvarId_608_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_631_};
return _res;
}
}
}
else
{
uint8_t v_tag_632_; 
lean_dec(v_mvarId_608_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_618_, v_tag_632_};
return _res;
}
}
}
else
{
uint8_t v_tag_633_; 
lean_dec(v_mvarId_608_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_614_, v_tag_633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congrCore___boxed(lean_object* v_mvarId_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v_res_640_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrCore(v_mvarId_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post(uint8_t v_closePost_641_, lean_object* v_mvarId_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l_Lean_Meta_Context_config(v_a_644_);
if (v_closePost_641_ == 0)
{
lean_dec_ref(v___x_655_);
goto v___jp_649_;
}
else
{
uint8_t v_transparency_656_; uint8_t v___x_657_; uint8_t v___x_658_; 
v_transparency_656_ = lean_ctor_get_uint8(v___x_655_, 9);
lean_dec_ref(v___x_655_);
v___x_657_ = 2;
v___x_658_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_656_, v___x_657_);
if (v___x_658_ == 0)
{
uint8_t v___x_659_; uint8_t v___x_660_; 
v___x_659_ = 4;
v___x_660_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_656_, v___x_659_);
if (v___x_660_ == 0)
{
lean_object* v___y_661_; uint8_t v___y_662_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrPre(v_mvarId_642_, v_a_644_, v_a_645_, v_a_646_, v_a_647_);
v___y_661_ = _res.v0;
v___y_662_ = _res.v1;
}
if (v___y_662_ == 0)
{
if (lean_obj_tag(v___y_661_) == 1)
{
lean_object* v_val_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v_tag_668_; 
v_val_663_ = lean_ctor_get(v___y_661_, 0);
lean_inc(v_val_663_);
lean_dec_ref_known(v___y_661_, 1);
v___x_664_ = lean_st_ref_take(v_a_643_);
v___x_665_ = lean_box(0);
v___x_666_ = lean_array_push(v___x_664_, v_val_663_);
v___x_667_ = lean_st_ref_put(v_a_643_, v___x_666_);
v_tag_668_ = 0;
struct lean_results_1 _res = {v___x_665_, v_tag_668_};
return _res;
}
else
{
lean_object* v___x_669_; uint8_t v_tag_670_; 
lean_dec(v___y_661_);
v___x_669_ = lean_box(0);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
}
else
{
uint8_t v_tag_671_; 
v_tag_671_ = 1;
struct lean_results_1 _res = {v___y_661_, v_tag_671_};
return _res;
}
}
else
{
goto v___jp_649_;
}
}
else
{
goto v___jp_649_;
}
}
v___jp_649_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; uint8_t v_tag_654_; 
v___x_650_ = lean_st_ref_take(v_a_643_);
v___x_651_ = lean_box(0);
v___x_652_ = lean_array_push(v___x_650_, v_mvarId_642_);
v___x_653_ = lean_st_ref_put(v_a_643_, v___x_652_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v___x_651_, v_tag_654_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post___boxed(lean_object* v_closePost_672_, lean_object* v_mvarId_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
uint8_t v_closePost_boxed_680_; lean_object* v_res_681_; 
v_closePost_boxed_680_ = lean_unbox(v_closePost_672_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post(v_closePost_boxed_680_, v_mvarId_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v_a_678_);
lean_dec_ref(v_a_677_);
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
lean_dec(v_a_674_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go(uint8_t v_closePre_682_, uint8_t v_closePost_683_, lean_object* v_n_684_, lean_object* v_mvarId_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v_val_693_; lean_object* v___y_710_; 
if (v_closePre_682_ == 0)
{
v_val_693_ = v_mvarId_685_;
goto v___jp_692_;
}
else
{
lean_object* v___x_717_; uint8_t v_transparency_718_; uint8_t v___x_719_; uint8_t v___x_720_; 
v___x_717_ = l_Lean_Meta_Context_config(v_a_687_);
v_transparency_718_ = lean_ctor_get_uint8(v___x_717_, 9);
lean_dec_ref(v___x_717_);
v___x_719_ = 2;
v___x_720_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v_keyedConfig_721_; uint8_t v_trackZetaDelta_722_; lean_object* v_zetaDeltaSet_723_; lean_object* v_lctx_724_; lean_object* v_localInstances_725_; lean_object* v_defEqCtx_x3f_726_; lean_object* v_synthPendingDepth_727_; lean_object* v_customCanUnfoldPredicate_x3f_728_; uint8_t v_univApprox_729_; uint8_t v_inTypeClassResolution_730_; uint8_t v_cacheInferType_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v_keyedConfig_721_ = lean_ctor_get(v_a_687_, 0);
v_trackZetaDelta_722_ = lean_ctor_get_uint8(v_a_687_, sizeof(void*)*7);
v_zetaDeltaSet_723_ = lean_ctor_get(v_a_687_, 1);
v_lctx_724_ = lean_ctor_get(v_a_687_, 2);
v_localInstances_725_ = lean_ctor_get(v_a_687_, 3);
v_defEqCtx_x3f_726_ = lean_ctor_get(v_a_687_, 4);
v_synthPendingDepth_727_ = lean_ctor_get(v_a_687_, 5);
v_customCanUnfoldPredicate_x3f_728_ = lean_ctor_get(v_a_687_, 6);
v_univApprox_729_ = lean_ctor_get_uint8(v_a_687_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_730_ = lean_ctor_get_uint8(v_a_687_, sizeof(void*)*7 + 2);
v_cacheInferType_731_ = lean_ctor_get_uint8(v_a_687_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_721_);
v___x_732_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_719_, v_keyedConfig_721_);
lean_inc(v_customCanUnfoldPredicate_x3f_728_);
lean_inc(v_synthPendingDepth_727_);
lean_inc(v_defEqCtx_x3f_726_);
lean_inc_ref(v_localInstances_725_);
lean_inc_ref(v_lctx_724_);
lean_inc(v_zetaDeltaSet_723_);
v___x_733_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v_zetaDeltaSet_723_);
lean_ctor_set(v___x_733_, 2, v_lctx_724_);
lean_ctor_set(v___x_733_, 3, v_localInstances_725_);
lean_ctor_set(v___x_733_, 4, v_defEqCtx_x3f_726_);
lean_ctor_set(v___x_733_, 5, v_synthPendingDepth_727_);
lean_ctor_set(v___x_733_, 6, v_customCanUnfoldPredicate_x3f_728_);
lean_ctor_set_uint8(v___x_733_, sizeof(void*)*7, v_trackZetaDelta_722_);
lean_ctor_set_uint8(v___x_733_, sizeof(void*)*7 + 1, v_univApprox_729_);
lean_ctor_set_uint8(v___x_733_, sizeof(void*)*7 + 2, v_inTypeClassResolution_730_);
lean_ctor_set_uint8(v___x_733_, sizeof(void*)*7 + 3, v_cacheInferType_731_);
{
struct lean_results_1 _res = l_Lean_MVarId_congrPre(v_mvarId_685_, v___x_733_, v_a_688_, v_a_689_, v_a_690_);
v___x_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_734_, 0, _res.v0);
}
lean_dec_ref_known(v___x_733_, 7);
v___y_710_ = v___x_734_;
goto v___jp_709_;
}
else
{
lean_object* v___x_735_; 
{
struct lean_results_1 _res = l_Lean_MVarId_congrPre(v_mvarId_685_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
v___x_735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_735_, 0, _res.v0);
}
v___y_710_ = v___x_735_;
goto v___jp_709_;
}
}
v___jp_692_:
{
lean_object* v_zero_694_; uint8_t v_isZero_695_; 
v_zero_694_ = lean_unsigned_to_nat(0u);
v_isZero_695_ = lean_nat_dec_eq(v_n_684_, v_zero_694_);
if (v_isZero_695_ == 1)
{
return l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post(v_closePost_683_, v_val_693_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
}
else
{
lean_object* v_one_698_; lean_object* v_n_699_; lean_object* v___x_700_; lean_object* v___y_701_; uint8_t v___y_702_; 
v_one_698_ = lean_unsigned_to_nat(1u);
v_n_699_ = lean_nat_sub(v_n_684_, v_one_698_);
lean_inc(v_val_693_);
v___x_700_ = lean_alloc_closure((void*)(l_Lean_MVarId_congrCore___boxed), 6, 1);
lean_closure_set(v___x_700_, 0, v_val_693_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_congrImplies_x3f_spec__1___redArg(v___x_700_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
if (lean_obj_tag(v___y_701_) == 1)
{
lean_object* v_val_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
lean_dec(v_val_693_);
v_val_703_ = lean_ctor_get(v___y_701_, 0);
lean_inc(v_val_703_);
lean_dec_ref_known(v___y_701_, 1);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0(v_closePre_682_, v_closePost_683_, v_n_699_, v_val_703_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
lean_dec(v_n_699_);
struct lean_results_1 _res = {v___y_704_, v___y_705_};
return _res;
}
else
{
lean_dec(v___y_701_);
lean_dec(v_n_699_);
return l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_post(v_closePost_683_, v_val_693_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
}
}
else
{
uint8_t v_tag_708_; 
lean_dec(v_n_699_);
lean_dec(v_val_693_);
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_708_};
return _res;
}
}
}
v___jp_709_:
{
if (lean_ptr_tag(v___y_710_) == 0)
{
lean_object* v_a_711_; 
v_a_711_ = lean_ctor_get(v___y_710_, 0);
lean_inc(v_a_711_);
lean_dec_ref_known(v___y_710_, 1);
if (lean_obj_tag(v_a_711_) == 1)
{
lean_object* v_val_712_; 
v_val_712_ = lean_ctor_get(v_a_711_, 0);
lean_inc(v_val_712_);
lean_dec_ref_known(v_a_711_, 1);
v_val_693_ = v_val_712_;
goto v___jp_692_;
}
else
{
lean_object* v___x_713_; uint8_t v_tag_714_; 
lean_dec(v_a_711_);
v___x_713_ = lean_box(0);
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
else
{
lean_object* v_a_715_; uint8_t v_tag_716_; 
v_a_715_ = lean_ctor_get(v___y_710_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v___y_710_, 1);
v_tag_716_ = 1;
struct lean_results_1 _res = {v_a_715_, v_tag_716_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0(uint8_t v_closePre_736_, uint8_t v_closePost_737_, lean_object* v_n_738_, lean_object* v_as_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
if (!lean_is_scalar(v_as_739_))
{
lean_object* v_head_748_; lean_object* v_tail_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
v_head_748_ = lean_ctor_get(v_as_739_, 0);
lean_inc(v_head_748_);
v_tail_749_ = lean_ctor_get(v_as_739_, 1);
lean_inc(v_tail_749_);
lean_dec_ref_known(v_as_739_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go(v_closePre_736_, v_closePost_737_, v_n_738_, v_head_748_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_dec(v___y_750_);
v_as_739_ = v_tail_749_;
goto _start;
}
else
{
lean_dec(v_tail_749_);
struct lean_results_1 _res = {v___y_750_, v___y_751_};
return _res;
}
}
else
{
lean_object* v___x_746_; uint8_t v_tag_747_; 
v___x_746_ = lean_box(0);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0___boxed(lean_object* v_closePre_754_, lean_object* v_closePost_755_, lean_object* v_n_756_, lean_object* v_as_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
uint8_t v_closePre_boxed_764_; uint8_t v_closePost_boxed_765_; lean_object* v_res_766_; 
v_closePre_boxed_764_ = lean_unbox(v_closePre_754_);
v_closePost_boxed_765_ = lean_unbox(v_closePost_755_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go_spec__0(v_closePre_boxed_764_, v_closePost_boxed_765_, v_n_756_, v_as_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec(v_n_756_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go___boxed(lean_object* v_closePre_767_, lean_object* v_closePost_768_, lean_object* v_n_769_, lean_object* v_mvarId_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
uint8_t v_closePre_boxed_777_; uint8_t v_closePost_boxed_778_; lean_object* v_res_779_; 
v_closePre_boxed_777_ = lean_unbox(v_closePre_767_);
v_closePost_boxed_778_ = lean_unbox(v_closePost_768_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go(v_closePre_boxed_777_, v_closePost_boxed_778_, v_n_769_, v_mvarId_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_);
v_res_779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_779_, 0, _res.v0);
}
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
lean_dec(v_a_771_);
lean_dec(v_n_769_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_congrN(lean_object* v_mvarId_782_, lean_object* v_depth_783_, uint8_t v_closePre_784_, uint8_t v_closePost_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___y_793_; uint8_t v___y_794_; 
v___x_791_ = ((lean_object*)(l_Lean_MVarId_congrN___closed__0));
v___x_792_ = lean_st_mk_ref(v___x_791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Congr_0__Lean_MVarId_congrN_go(v_closePre_784_, v_closePost_785_, v_depth_783_, v_mvarId_782_, v___x_792_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v_tag_797_; 
lean_dec(v___y_793_);
v___x_795_ = lean_st_ref_get(v___x_792_);
lean_dec(v___x_792_);
v___x_796_ = lean_array_to_list(v___x_795_);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
else
{
uint8_t v_tag_798_; 
lean_dec(v___x_792_);
v_tag_798_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_798_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_congrN___boxed(lean_object* v_mvarId_799_, lean_object* v_depth_800_, lean_object* v_closePre_801_, lean_object* v_closePost_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
uint8_t v_closePre_boxed_808_; uint8_t v_closePost_boxed_809_; lean_object* v_res_810_; 
v_closePre_boxed_808_ = lean_unbox(v_closePre_801_);
v_closePost_boxed_809_ = lean_unbox(v_closePost_802_);
{
struct lean_results_1 _res = l_Lean_MVarId_congrN(v_mvarId_799_, v_depth_800_, v_closePre_boxed_808_, v_closePost_boxed_809_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_depth_800_);
return v_res_810_;
}
}
lean_object* runtime_initialize_Lean_Meta_CongrTheorems(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Congr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Congr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_CongrTheorems(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Congr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Congr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Congr(builtin);
}
#ifdef __cplusplus
}
#endif
