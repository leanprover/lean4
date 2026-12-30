// Lean compiler output
// Module: Lean.Meta.Tactic.Refl
// Imports: public import Lean.Meta.Reduce public import Lean.Meta.Tactic.Apply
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_refl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__0_value;
static const lean_string_object l_Lean_MVarId_refl___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_refl___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_refl___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__2_value;
static const lean_string_object l_Lean_MVarId_refl___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "equality lhs"};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_MVarId_refl___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_refl___lam__0___closed__4;
static const lean_string_object l_Lean_MVarId_refl___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "\nis not definitionally equal to rhs"};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__5 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_MVarId_refl___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_refl___lam__0___closed__6;
static const lean_ctor_object l_Lean_MVarId_refl___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_refl___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__7 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__7_value;
static const lean_string_object l_Lean_MVarId_refl___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l_Lean_MVarId_refl___lam__0___closed__8 = (const lean_object*)&l_Lean_MVarId_refl___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_MVarId_refl___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_refl___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_refl___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_refl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_refl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_MVarId_refl___closed__0 = (const lean_object*)&l_Lean_MVarId_refl___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_refl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_refl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 180, 45, 223, 5, 219, 138, 223)}};
static const lean_object* l_Lean_MVarId_refl___closed__1 = (const lean_object*)&l_Lean_MVarId_refl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_refl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reflOrProve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reflOrProve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_heqOfEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "heq_of_eq"};
static const lean_object* l_Lean_MVarId_heqOfEq___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_heqOfEq___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_heqOfEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_heqOfEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 243, 206, 193, 60, 85, 181, 135)}};
static const lean_object* l_Lean_MVarId_heqOfEq___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_heqOfEq___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_heqOfEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_MVarId_heqOfEq___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_heqOfEq___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_eqOfHEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_of_heq"};
static const lean_object* l_Lean_MVarId_eqOfHEq___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_eqOfHEq___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_eqOfHEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_eqOfHEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 61, 104, 192, 47, 1, 246, 178)}};
static const lean_object* l_Lean_MVarId_eqOfHEq___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_eqOfHEq___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eqOfHEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_eqOfHEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eqOfHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_eqOfHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_hrefl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_MVarId_hrefl___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_hrefl___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_hrefl___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_hrefl___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_MVarId_hrefl___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_hrefl___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_MVarId_refl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 202, 227, 45, 204, 223, 127, 41)}};
static const lean_object* l_Lean_MVarId_hrefl___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_hrefl___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_hrefl___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hrefl"};
static const lean_object* l_Lean_MVarId_hrefl___lam__1___closed__0 = (const lean_object*)&l_Lean_MVarId_hrefl___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_hrefl___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_hrefl___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 0, 103, 192, 146, 115, 118, 96)}};
static const lean_object* l_Lean_MVarId_hrefl___lam__1___closed__1 = (const lean_object*)&l_Lean_MVarId_hrefl___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(lean_object* v_mvarId_45_, lean_object* v_x_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_45_, v_x_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
uint8_t v_tag_54_; 
v_tag_54_ = 0;
struct lean_results_1 _res = {v___y_52_, v_tag_54_};
return _res;
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg___boxed(lean_object* v_mvarId_56_, lean_object* v_x_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_56_, v_x_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2(lean_object* v_00_u03b1_64_, lean_object* v_mvarId_65_, lean_object* v_x_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_65_, v_x_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___boxed(lean_object* v_00_u03b1_74_, lean_object* v_mvarId_75_, lean_object* v_x_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2(v_00_u03b1_74_, v_mvarId_75_, v_x_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_83_, lean_object* v_x_84_, lean_object* v_x_85_, lean_object* v_x_86_){
_start:
{
lean_object* v_ks_87_; lean_object* v_vs_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_112_; 
v_ks_87_ = lean_ctor_get(v_x_83_, 0);
v_vs_88_ = lean_ctor_get(v_x_83_, 1);
v_isSharedCheck_112_ = !lean_is_exclusive(v_x_83_);
if (v_isSharedCheck_112_ == 0)
{
v___x_90_ = v_x_83_;
v_isShared_91_ = v_isSharedCheck_112_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_vs_88_);
lean_inc(v_ks_87_);
lean_dec(v_x_83_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_112_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = lean_array_get_size(v_ks_87_);
v___x_93_ = lean_nat_dec_lt(v_x_84_, v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_97_; 
lean_dec(v_x_84_);
v___x_94_ = lean_array_push(v_ks_87_, v_x_85_);
v___x_95_ = lean_array_push(v_vs_88_, v_x_86_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v___x_95_);
lean_ctor_set(v___x_90_, 0, v___x_94_);
v___x_97_ = v___x_90_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_94_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v___x_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
else
{
lean_object* v_k_x27_99_; uint8_t v___x_100_; 
v_k_x27_99_ = lean_array_fget_borrowed(v_ks_87_, v_x_84_);
v___x_100_ = l_Lean_instBEqMVarId_beq(v_x_85_, v_k_x27_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_102_; 
if (v_isShared_91_ == 0)
{
v___x_102_ = v___x_90_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_ks_87_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_vs_88_);
v___x_102_ = v_reuseFailAlloc_106_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = lean_unsigned_to_nat(1u);
v___x_104_ = lean_nat_add(v_x_84_, v___x_103_);
lean_dec(v_x_84_);
v_x_83_ = v___x_102_;
v_x_84_ = v___x_104_;
goto _start;
}
}
else
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_110_; 
v___x_107_ = lean_array_fset(v_ks_87_, v_x_84_, v_x_85_);
v___x_108_ = lean_array_fset(v_vs_88_, v_x_84_, v_x_86_);
lean_dec(v_x_84_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v___x_108_);
lean_ctor_set(v___x_90_, 0, v___x_107_);
v___x_110_ = v___x_90_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_107_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v___x_108_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
return v___x_110_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_113_, lean_object* v_k_114_, lean_object* v_v_115_){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_113_, v___x_116_, v_k_114_, v_v_115_);
return v___x_117_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(lean_object* v_x_119_, size_t v_x_120_, size_t v_x_121_, lean_object* v_x_122_, lean_object* v_x_123_){
_start:
{
if (lean_ptr_tag(v_x_119_) == 0)
{
lean_object* v_es_124_; size_t v___x_125_; size_t v___x_126_; lean_object* v_j_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_es_124_ = lean_ctor_get(v_x_119_, 0);
v___x_125_ = ((size_t)31ULL);
v___x_126_ = lean_usize_land(v_x_120_, v___x_125_);
v_j_127_ = lean_usize_to_nat(v___x_126_);
v___x_128_ = lean_array_get_size(v_es_124_);
v___x_129_ = lean_nat_dec_lt(v_j_127_, v___x_128_);
if (v___x_129_ == 0)
{
lean_dec(v_j_127_);
lean_dec(v_x_123_);
lean_dec(v_x_122_);
return v_x_119_;
}
else
{
lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_169_; 
lean_inc_ref(v_es_124_);
v_isSharedCheck_169_ = !lean_is_exclusive(v_x_119_);
if (v_isSharedCheck_169_ == 0)
{
lean_object* v_unused_170_; 
v_unused_170_ = lean_ctor_get(v_x_119_, 0);
lean_dec(v_unused_170_);
v___x_131_ = v_x_119_;
v_isShared_132_ = v_isSharedCheck_169_;
goto v_resetjp_130_;
}
else
{
lean_dec(v_x_119_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_169_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v_xs_133_; lean_object* v_v_134_; lean_object* v___x_135_; lean_object* v_xs_x27_136_; lean_object* v___y_138_; 
v_xs_133_ = lean_ensure_exclusive_array(v_es_124_);
v_v_134_ = lean_array_fget_borrowed(v_xs_133_, v_j_127_);
v___x_135_ = lean_box(0);
v_xs_x27_136_ = lean_array_fset_exclusive_no_dec(v_xs_133_, v_j_127_, v___x_135_);
switch(lean_obj_tag(v_v_134_))
{
case 0:
{
lean_object* v_key_143_; lean_object* v_val_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_154_; 
v_key_143_ = lean_ctor_get(v_v_134_, 0);
v_val_144_ = lean_ctor_get(v_v_134_, 1);
v_isSharedCheck_154_ = !lean_is_exclusive(v_v_134_);
if (v_isSharedCheck_154_ == 0)
{
v___x_146_ = v_v_134_;
v_isShared_147_ = v_isSharedCheck_154_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_val_144_);
lean_inc(v_key_143_);
lean_dec(v_v_134_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_154_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
uint8_t v___x_148_; 
v___x_148_ = l_Lean_instBEqMVarId_beq(v_x_122_, v_key_143_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_del_object(v___x_146_);
v___x_149_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_143_, v_val_144_, v_x_122_, v_x_123_);
v___x_150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
v___y_138_ = v___x_150_;
goto v___jp_137_;
}
else
{
lean_object* v___x_152_; 
lean_dec(v_val_144_);
lean_dec(v_key_143_);
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 1, v_x_123_);
lean_ctor_set(v___x_146_, 0, v_x_122_);
v___x_152_ = v___x_146_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_x_122_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_x_123_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
v___y_138_ = v___x_152_;
goto v___jp_137_;
}
}
}
}
case 1:
{
lean_object* v_node_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_167_; 
v_node_155_ = lean_ctor_get(v_v_134_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v_v_134_);
if (v_isSharedCheck_167_ == 0)
{
v___x_157_ = v_v_134_;
v_isShared_158_ = v_isSharedCheck_167_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_node_155_);
lean_dec(v_v_134_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_167_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
size_t v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_159_ = ((size_t)5ULL);
v___x_160_ = lean_usize_shift_right(v_x_120_, v___x_159_);
v___x_161_ = ((size_t)1ULL);
v___x_162_ = lean_usize_add(v_x_121_, v___x_161_);
v___x_163_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(v_node_155_, v___x_160_, v___x_162_, v_x_122_, v_x_123_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_163_);
v___x_165_ = v___x_157_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
v___y_138_ = v___x_165_;
goto v___jp_137_;
}
}
}
case 2:
{
lean_object* v___x_168_; 
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v_x_122_);
lean_ctor_set(v___x_168_, 1, v_x_123_);
v___y_138_ = v___x_168_;
goto v___jp_137_;
}
default: LEAN_UNREACHABLE();
}
v___jp_137_:
{
lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_139_ = lean_array_fset(v_xs_x27_136_, v_j_127_, v___y_138_);
lean_dec(v_j_127_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 0, v___x_139_);
v___x_141_ = v___x_131_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v___x_139_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
}
}
else
{
lean_object* v_ks_171_; lean_object* v_vs_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_190_; 
v_ks_171_ = lean_ctor_get(v_x_119_, 0);
v_vs_172_ = lean_ctor_get(v_x_119_, 1);
v_isSharedCheck_190_ = !lean_is_exclusive(v_x_119_);
if (v_isSharedCheck_190_ == 0)
{
v___x_174_ = v_x_119_;
v_isShared_175_ = v_isSharedCheck_190_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_vs_172_);
lean_inc(v_ks_171_);
lean_dec(v_x_119_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_190_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_177_; 
if (v_isShared_175_ == 0)
{
v___x_177_ = v___x_174_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_ks_171_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_vs_172_);
v___x_177_ = v_reuseFailAlloc_189_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
lean_object* v_newNode_178_; size_t v___x_179_; uint8_t v___x_180_; 
v_newNode_178_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4___redArg(v___x_177_, v_x_122_, v_x_123_);
v___x_179_ = ((size_t)7ULL);
v___x_180_ = lean_usize_dec_le(v___x_179_, v_x_121_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_181_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_178_);
v___x_182_ = lean_unsigned_to_nat(4u);
v___x_183_ = lean_nat_dec_lt(v___x_181_, v___x_182_);
lean_dec(v___x_181_);
if (v___x_183_ == 0)
{
lean_object* v_ks_184_; lean_object* v_vs_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v_ks_184_ = lean_ctor_get(v_newNode_178_, 0);
lean_inc_ref(v_ks_184_);
v_vs_185_ = lean_ctor_get(v_newNode_178_, 1);
lean_inc_ref(v_vs_185_);
lean_dec_ref(v_newNode_178_);
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_188_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg(v_x_121_, v_ks_184_, v_vs_185_, v___x_186_, v___x_187_);
lean_dec_ref(v_vs_185_);
lean_dec_ref(v_ks_184_);
return v___x_188_;
}
else
{
return v_newNode_178_;
}
}
else
{
return v_newNode_178_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_191_, lean_object* v_keys_192_, lean_object* v_vals_193_, lean_object* v_i_194_, lean_object* v_entries_195_){
_start:
{
lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_196_ = lean_array_get_size(v_keys_192_);
v___x_197_ = lean_nat_dec_lt(v_i_194_, v___x_196_);
if (v___x_197_ == 0)
{
lean_dec(v_i_194_);
return v_entries_195_;
}
else
{
lean_object* v_k_198_; lean_object* v_v_199_; uint64_t v___x_200_; size_t v_h_201_; size_t v___x_202_; lean_object* v___x_203_; size_t v___x_204_; size_t v___x_205_; size_t v___x_206_; size_t v_h_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v_k_198_ = lean_array_fget_borrowed(v_keys_192_, v_i_194_);
v_v_199_ = lean_array_fget_borrowed(v_vals_193_, v_i_194_);
v___x_200_ = l_Lean_instHashableMVarId_hash(v_k_198_);
v_h_201_ = lean_uint64_to_usize(v___x_200_);
v___x_202_ = ((size_t)5ULL);
v___x_203_ = lean_unsigned_to_nat(1u);
v___x_204_ = ((size_t)1ULL);
v___x_205_ = lean_usize_sub(v_depth_191_, v___x_204_);
v___x_206_ = lean_usize_mul(v___x_202_, v___x_205_);
v_h_207_ = lean_usize_shift_right(v_h_201_, v___x_206_);
v___x_208_ = lean_nat_add(v_i_194_, v___x_203_);
lean_dec(v_i_194_);
lean_inc(v_v_199_);
lean_inc(v_k_198_);
v___x_209_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(v_entries_195_, v_h_207_, v_depth_191_, v_k_198_, v_v_199_);
v_i_194_ = v___x_208_;
v_entries_195_ = v___x_209_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_211_, lean_object* v_keys_212_, lean_object* v_vals_213_, lean_object* v_i_214_, lean_object* v_entries_215_){
_start:
{
size_t v_depth_boxed_216_; lean_object* v_res_217_; 
v_depth_boxed_216_ = lean_unbox_usize(v_depth_211_);
lean_dec(v_depth_211_);
v_res_217_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_216_, v_keys_212_, v_vals_213_, v_i_214_, v_entries_215_);
lean_dec_ref(v_vals_213_);
lean_dec_ref(v_keys_212_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_, lean_object* v_x_221_, lean_object* v_x_222_){
_start:
{
size_t v_x_2144__boxed_223_; size_t v_x_2145__boxed_224_; lean_object* v_res_225_; 
v_x_2144__boxed_223_ = lean_unbox_usize(v_x_219_);
lean_dec(v_x_219_);
v_x_2145__boxed_224_ = lean_unbox_usize(v_x_220_);
lean_dec(v_x_220_);
v_res_225_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(v_x_218_, v_x_2144__boxed_223_, v_x_2145__boxed_224_, v_x_221_, v_x_222_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1___redArg(lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
uint64_t v___x_229_; size_t v___x_230_; size_t v___x_231_; lean_object* v___x_232_; 
v___x_229_ = l_Lean_instHashableMVarId_hash(v_x_227_);
v___x_230_ = lean_uint64_to_usize(v___x_229_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(v_x_226_, v___x_230_, v___x_231_, v_x_227_, v_x_228_);
return v___x_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg(lean_object* v_mvarId_233_, lean_object* v_val_234_, lean_object* v___y_235_){
_start:
{
lean_object* v___x_237_; lean_object* v_mctx_238_; lean_object* v_cache_239_; lean_object* v_zetaDeltaFVarIds_240_; lean_object* v_postponed_241_; lean_object* v_diag_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_271_; 
v___x_237_ = lean_st_ref_take(v___y_235_);
v_mctx_238_ = lean_ctor_get(v___x_237_, 0);
v_cache_239_ = lean_ctor_get(v___x_237_, 1);
v_zetaDeltaFVarIds_240_ = lean_ctor_get(v___x_237_, 2);
v_postponed_241_ = lean_ctor_get(v___x_237_, 3);
v_diag_242_ = lean_ctor_get(v___x_237_, 4);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_271_ == 0)
{
v___x_244_ = v___x_237_;
v_isShared_245_ = v_isSharedCheck_271_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_diag_242_);
lean_inc(v_postponed_241_);
lean_inc(v_zetaDeltaFVarIds_240_);
lean_inc(v_cache_239_);
lean_inc(v_mctx_238_);
lean_dec(v___x_237_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_271_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v_depth_246_; lean_object* v_levelAssignDepth_247_; lean_object* v_lmvarCounter_248_; lean_object* v_mvarCounter_249_; lean_object* v_lDecls_250_; lean_object* v_decls_251_; lean_object* v_userNames_252_; lean_object* v_lAssignment_253_; lean_object* v_eAssignment_254_; lean_object* v_dAssignment_255_; lean_object* v_instanceTypedMVars_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_270_; 
v_depth_246_ = lean_ctor_get(v_mctx_238_, 0);
v_levelAssignDepth_247_ = lean_ctor_get(v_mctx_238_, 1);
v_lmvarCounter_248_ = lean_ctor_get(v_mctx_238_, 2);
v_mvarCounter_249_ = lean_ctor_get(v_mctx_238_, 3);
v_lDecls_250_ = lean_ctor_get(v_mctx_238_, 4);
v_decls_251_ = lean_ctor_get(v_mctx_238_, 5);
v_userNames_252_ = lean_ctor_get(v_mctx_238_, 6);
v_lAssignment_253_ = lean_ctor_get(v_mctx_238_, 7);
v_eAssignment_254_ = lean_ctor_get(v_mctx_238_, 8);
v_dAssignment_255_ = lean_ctor_get(v_mctx_238_, 9);
v_instanceTypedMVars_256_ = lean_ctor_get(v_mctx_238_, 10);
v_isSharedCheck_270_ = !lean_is_exclusive(v_mctx_238_);
if (v_isSharedCheck_270_ == 0)
{
v___x_258_ = v_mctx_238_;
v_isShared_259_ = v_isSharedCheck_270_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_instanceTypedMVars_256_);
lean_inc(v_dAssignment_255_);
lean_inc(v_eAssignment_254_);
lean_inc(v_lAssignment_253_);
lean_inc(v_userNames_252_);
lean_inc(v_decls_251_);
lean_inc(v_lDecls_250_);
lean_inc(v_mvarCounter_249_);
lean_inc(v_lmvarCounter_248_);
lean_inc(v_levelAssignDepth_247_);
lean_inc(v_depth_246_);
lean_dec(v_mctx_238_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_270_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_260_ = lean_box(0);
v___x_261_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1___redArg(v_eAssignment_254_, v_mvarId_233_, v_val_234_);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 8, v___x_261_);
v___x_263_ = v___x_258_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_depth_246_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_levelAssignDepth_247_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_lmvarCounter_248_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v_mvarCounter_249_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v_lDecls_250_);
lean_ctor_set(v_reuseFailAlloc_269_, 5, v_decls_251_);
lean_ctor_set(v_reuseFailAlloc_269_, 6, v_userNames_252_);
lean_ctor_set(v_reuseFailAlloc_269_, 7, v_lAssignment_253_);
lean_ctor_set(v_reuseFailAlloc_269_, 8, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_269_, 9, v_dAssignment_255_);
lean_ctor_set(v_reuseFailAlloc_269_, 10, v_instanceTypedMVars_256_);
v___x_263_ = v_reuseFailAlloc_269_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_265_; 
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 0, v___x_263_);
v___x_265_ = v___x_244_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_263_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_cache_239_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_zetaDeltaFVarIds_240_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v_postponed_241_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v_diag_242_);
v___x_265_ = v_reuseFailAlloc_268_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_266_; uint8_t v_tag_267_; 
v___x_266_ = lean_st_ref_put(v___y_235_, v___x_265_);
v_tag_267_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_267_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg___boxed(lean_object* v_mvarId_272_, lean_object* v_val_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg(v_mvarId_272_, v_val_273_, v___y_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v___y_274_);
return v_res_276_;
}
}
static lean_object* _init_l_Lean_MVarId_refl___lam__0___closed__4(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__3));
v___x_283_ = l_Lean_stringToMessageData(v___x_282_);
return v___x_283_;
}
}
static lean_object* _init_l_Lean_MVarId_refl___lam__0___closed__6(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__5));
v___x_286_ = l_Lean_stringToMessageData(v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_MVarId_refl___lam__0___closed__9(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__8));
v___x_291_ = l_Lean_stringToMessageData(v___x_290_);
return v___x_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_refl___lam__0(lean_object* v_mvarId_292_, lean_object* v___x_293_, lean_object* v___x_294_, uint8_t v_check_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v___y_301_; uint8_t v___y_302_; 
lean_inc(v_mvarId_292_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_292_, v___x_293_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
if (v___y_302_ == 0)
{
lean_object* v___y_303_; uint8_t v___y_304_; 
lean_dec(v___y_301_);
lean_inc(v_mvarId_292_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_292_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
lean_object* v___y_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_350_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__7));
v___x_351_ = lean_unsigned_to_nat(3u);
v___x_352_ = l_Lean_Expr_isAppOfArity(v___y_303_, v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___y_359_; uint8_t v___y_360_; 
v___x_353_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__2));
lean_inc(v_mvarId_292_);
v___x_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_354_, 0, v_mvarId_292_);
v___x_355_ = lean_obj_once(&l_Lean_MVarId_refl___lam__0___closed__9, &l_Lean_MVarId_refl___lam__0___closed__9_once, _init_l_Lean_MVarId_refl___lam__0___closed__9);
lean_inc(v___y_303_);
v___x_356_ = l_Lean_indentExpr(v___y_303_);
v___x_357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_355_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_353_, v___x_354_, v___x_358_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_dec_ref_known(v___x_358_, 1);
if (v___y_360_ == 0)
{
lean_dec(v___y_359_);
v___y_323_ = v___y_296_;
v___y_324_ = v___y_297_;
v___y_325_ = v___y_298_;
v___y_326_ = v___y_299_;
goto v___jp_322_;
}
else
{
lean_dec(v___y_303_);
lean_dec_ref(v___x_294_);
lean_dec(v_mvarId_292_);
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
}
else
{
v___y_323_ = v___y_296_;
v___y_324_ = v___y_297_;
v___y_325_ = v___y_298_;
v___y_326_ = v___y_299_;
goto v___jp_322_;
}
v___jp_305_:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_312_ = l_Lean_Expr_getAppFn(v___y_303_);
lean_dec(v___y_303_);
v___x_313_ = l_Lean_Expr_constLevels_x21(v___x_312_);
lean_dec_ref(v___x_312_);
v___x_314_ = l_Lean_Expr_appFn_x21(v___y_307_);
lean_dec_ref(v___y_307_);
v___x_315_ = l_Lean_Expr_appArg_x21(v___x_314_);
lean_dec_ref(v___x_314_);
v___x_316_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__0));
v___x_317_ = l_Lean_Name_mkStr2(v___x_316_, v___x_294_);
v___x_318_ = l_Lean_mkConst(v___x_317_, v___x_313_);
v___x_319_ = l_Lean_mkAppB(v___x_318_, v___x_315_, v___y_306_);
return l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg(v_mvarId_292_, v___x_319_, v___y_309_);
}
v___jp_322_:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___y_329_; uint8_t v___y_330_; lean_object* v___x_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
v___x_327_ = l_Lean_Expr_appFn_x21(v___y_303_);
v___x_328_ = l_Lean_Expr_appArg_x21(v___x_327_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(v___x_328_, v___y_324_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
v___x_331_ = l_Lean_Expr_appArg_x21(v___y_303_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_refl_spec__0___redArg(v___x_331_, v___y_324_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v_check_295_ == 0)
{
lean_dec(v___y_332_);
v___y_306_ = v___y_329_;
v___y_307_ = v___x_327_;
v___y_308_ = v___y_323_;
v___y_309_ = v___y_324_;
v___y_310_ = v___y_325_;
v___y_311_ = v___y_326_;
goto v___jp_305_;
}
else
{
lean_object* v___y_334_; uint8_t v___y_335_; 
lean_inc(v___y_332_);
lean_inc(v___y_329_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_329_, v___y_332_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
if (v___y_335_ == 0)
{
uint8_t v___x_336_; 
v___x_336_ = lean_unbox(v___y_334_);
lean_dec(v___y_334_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___y_347_; uint8_t v___y_348_; 
v___x_337_ = ((lean_object*)(l_Lean_MVarId_refl___lam__0___closed__2));
lean_inc(v_mvarId_292_);
v___x_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_338_, 0, v_mvarId_292_);
v___x_339_ = lean_obj_once(&l_Lean_MVarId_refl___lam__0___closed__4, &l_Lean_MVarId_refl___lam__0___closed__4_once, _init_l_Lean_MVarId_refl___lam__0___closed__4);
lean_inc(v___y_329_);
v___x_340_ = l_Lean_indentExpr(v___y_329_);
v___x_341_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_339_);
lean_ctor_set(v___x_341_, 1, v___x_340_);
v___x_342_ = lean_obj_once(&l_Lean_MVarId_refl___lam__0___closed__6, &l_Lean_MVarId_refl___lam__0___closed__6_once, _init_l_Lean_MVarId_refl___lam__0___closed__6);
v___x_343_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_341_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
v___x_344_ = l_Lean_indentExpr(v___y_332_);
v___x_345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_343_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
v___x_346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_337_, v___x_338_, v___x_346_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
lean_dec_ref_known(v___x_346_, 1);
if (v___y_348_ == 0)
{
lean_dec(v___y_347_);
v___y_306_ = v___y_329_;
v___y_307_ = v___x_327_;
v___y_308_ = v___y_323_;
v___y_309_ = v___y_324_;
v___y_310_ = v___y_325_;
v___y_311_ = v___y_326_;
goto v___jp_305_;
}
else
{
lean_dec(v___y_329_);
lean_dec_ref(v___x_327_);
lean_dec(v___y_303_);
lean_dec_ref(v___x_294_);
lean_dec(v_mvarId_292_);
struct lean_results_1 _res = {v___y_347_, v___y_348_};
return _res;
}
}
else
{
lean_dec(v___y_332_);
v___y_306_ = v___y_329_;
v___y_307_ = v___x_327_;
v___y_308_ = v___y_323_;
v___y_309_ = v___y_324_;
v___y_310_ = v___y_325_;
v___y_311_ = v___y_326_;
goto v___jp_305_;
}
}
else
{
uint8_t v_tag_349_; 
lean_dec(v___y_332_);
lean_dec(v___y_329_);
lean_dec_ref(v___x_327_);
lean_dec(v___y_303_);
lean_dec_ref(v___x_294_);
lean_dec(v_mvarId_292_);
v_tag_349_ = 1;
struct lean_results_1 _res = {v___y_334_, v_tag_349_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_361_; 
lean_dec_ref(v___x_294_);
lean_dec(v_mvarId_292_);
v_tag_361_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_361_};
return _res;
}
}
else
{
lean_dec_ref(v___x_294_);
lean_dec(v_mvarId_292_);
struct lean_results_1 _res = {v___y_301_, v___y_302_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_refl___lam__0___boxed(lean_object* v_mvarId_362_, lean_object* v___x_363_, lean_object* v___x_364_, lean_object* v_check_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
uint8_t v_check_boxed_371_; lean_object* v_res_372_; 
v_check_boxed_371_ = lean_unbox(v_check_365_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl___lam__0(v_mvarId_362_, v___x_363_, v___x_364_, v_check_boxed_371_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_refl(lean_object* v_mvarId_376_, uint8_t v_check_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___f_386_; 
v___x_383_ = ((lean_object*)(l_Lean_MVarId_refl___closed__0));
v___x_384_ = ((lean_object*)(l_Lean_MVarId_refl___closed__1));
v___x_385_ = lean_box(v_check_377_);
lean_inc(v_mvarId_376_);
v___f_386_ = lean_alloc_closure((void*)(l_Lean_MVarId_refl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_386_, 0, v_mvarId_376_);
lean_closure_set(v___f_386_, 1, v___x_384_);
lean_closure_set(v___f_386_, 2, v___x_383_);
lean_closure_set(v___f_386_, 3, v___x_385_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_376_, v___f_386_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_refl___boxed(lean_object* v_mvarId_389_, lean_object* v_check_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
uint8_t v_check_boxed_396_; lean_object* v_res_397_; 
v_check_boxed_396_ = lean_unbox(v_check_390_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_mvarId_389_, v_check_boxed_396_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
v_res_397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_397_, 0, _res.v0);
}
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
return v_res_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1(lean_object* v_mvarId_398_, lean_object* v_val_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___redArg(v_mvarId_398_, v_val_399_, v___y_401_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1___boxed(lean_object* v_mvarId_407_, lean_object* v_val_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1(v_mvarId_407_, v_val_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1(lean_object* v_00_u03b2_415_, lean_object* v_x_416_, lean_object* v_x_417_, lean_object* v_x_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1___redArg(v_x_416_, v_x_417_, v_x_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_420_, lean_object* v_x_421_, size_t v_x_422_, size_t v_x_423_, lean_object* v_x_424_, lean_object* v_x_425_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___redArg(v_x_421_, v_x_422_, v_x_423_, v_x_424_, v_x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_427_, lean_object* v_x_428_, lean_object* v_x_429_, lean_object* v_x_430_, lean_object* v_x_431_, lean_object* v_x_432_){
_start:
{
size_t v_x_2622__boxed_433_; size_t v_x_2623__boxed_434_; lean_object* v_res_435_; 
v_x_2622__boxed_433_ = lean_unbox_usize(v_x_429_);
lean_dec(v_x_429_);
v_x_2623__boxed_434_ = lean_unbox_usize(v_x_430_);
lean_dec(v_x_430_);
v_res_435_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3(v_00_u03b2_427_, v_x_428_, v_x_2622__boxed_433_, v_x_2623__boxed_434_, v_x_431_, v_x_432_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_436_, lean_object* v_n_437_, lean_object* v_k_438_, lean_object* v_v_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4___redArg(v_n_437_, v_k_438_, v_v_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_441_, size_t v_depth_442_, lean_object* v_keys_443_, lean_object* v_vals_444_, lean_object* v_heq_445_, lean_object* v_i_446_, lean_object* v_entries_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_442_, v_keys_443_, v_vals_444_, v_i_446_, v_entries_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_449_, lean_object* v_depth_450_, lean_object* v_keys_451_, lean_object* v_vals_452_, lean_object* v_heq_453_, lean_object* v_i_454_, lean_object* v_entries_455_){
_start:
{
size_t v_depth_boxed_456_; lean_object* v_res_457_; 
v_depth_boxed_456_ = lean_unbox_usize(v_depth_450_);
lean_dec(v_depth_450_);
v_res_457_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_449_, v_depth_boxed_456_, v_keys_451_, v_vals_452_, v_heq_453_, v_i_454_, v_entries_455_);
lean_dec_ref(v_vals_452_);
lean_dec_ref(v_keys_451_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_458_, lean_object* v_x_459_, lean_object* v_x_460_, lean_object* v_x_461_, lean_object* v_x_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_refl_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_459_, v_x_460_, v_x_461_, v_x_462_);
return v___x_463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reflOrProve(lean_object* v_rfl_464_, lean_object* v_prove_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___x_471_; uint8_t v_foApprox_472_; uint8_t v_ctxApprox_473_; uint8_t v_quasiPatternApprox_474_; uint8_t v_constApprox_475_; uint8_t v_isDefEqStuckEx_476_; uint8_t v_unificationHints_477_; uint8_t v_proofIrrelevance_478_; uint8_t v_assignSyntheticOpaque_479_; uint8_t v_offsetCnstrs_480_; uint8_t v_transparency_481_; uint8_t v_etaStruct_482_; uint8_t v_univApprox_483_; uint8_t v_iota_484_; uint8_t v_beta_485_; uint8_t v_proj_486_; uint8_t v_zeta_487_; uint8_t v_zetaDelta_488_; uint8_t v_zetaUnused_489_; uint8_t v_zetaHave_490_; uint8_t v_canUnfoldPredicateConfig_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_530_; 
v___x_471_ = l_Lean_Meta_Context_config(v_a_466_);
v_foApprox_472_ = lean_ctor_get_uint8(v___x_471_, 0);
v_ctxApprox_473_ = lean_ctor_get_uint8(v___x_471_, 1);
v_quasiPatternApprox_474_ = lean_ctor_get_uint8(v___x_471_, 2);
v_constApprox_475_ = lean_ctor_get_uint8(v___x_471_, 3);
v_isDefEqStuckEx_476_ = lean_ctor_get_uint8(v___x_471_, 4);
v_unificationHints_477_ = lean_ctor_get_uint8(v___x_471_, 5);
v_proofIrrelevance_478_ = lean_ctor_get_uint8(v___x_471_, 6);
v_assignSyntheticOpaque_479_ = lean_ctor_get_uint8(v___x_471_, 7);
v_offsetCnstrs_480_ = lean_ctor_get_uint8(v___x_471_, 8);
v_transparency_481_ = lean_ctor_get_uint8(v___x_471_, 9);
v_etaStruct_482_ = lean_ctor_get_uint8(v___x_471_, 10);
v_univApprox_483_ = lean_ctor_get_uint8(v___x_471_, 11);
v_iota_484_ = lean_ctor_get_uint8(v___x_471_, 12);
v_beta_485_ = lean_ctor_get_uint8(v___x_471_, 13);
v_proj_486_ = lean_ctor_get_uint8(v___x_471_, 14);
v_zeta_487_ = lean_ctor_get_uint8(v___x_471_, 15);
v_zetaDelta_488_ = lean_ctor_get_uint8(v___x_471_, 16);
v_zetaUnused_489_ = lean_ctor_get_uint8(v___x_471_, 17);
v_zetaHave_490_ = lean_ctor_get_uint8(v___x_471_, 18);
v_canUnfoldPredicateConfig_491_ = lean_ctor_get_uint8(v___x_471_, 19);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_530_ == 0)
{
v___x_493_ = v___x_471_;
v_isShared_494_ = v_isSharedCheck_530_;
goto v_resetjp_492_;
}
else
{
lean_dec(v___x_471_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_530_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
uint8_t v_trackZetaDelta_495_; lean_object* v_zetaDeltaSet_496_; lean_object* v_lctx_497_; lean_object* v_localInstances_498_; lean_object* v_defEqCtx_x3f_499_; lean_object* v_synthPendingDepth_500_; lean_object* v_customCanUnfoldPredicate_x3f_501_; uint8_t v_univApprox_502_; uint8_t v_inTypeClassResolution_503_; uint8_t v_cacheInferType_504_; uint8_t v___x_505_; lean_object* v___x_507_; 
v_trackZetaDelta_495_ = lean_ctor_get_uint8(v_a_466_, sizeof(void*)*7);
v_zetaDeltaSet_496_ = lean_ctor_get(v_a_466_, 1);
v_lctx_497_ = lean_ctor_get(v_a_466_, 2);
v_localInstances_498_ = lean_ctor_get(v_a_466_, 3);
v_defEqCtx_x3f_499_ = lean_ctor_get(v_a_466_, 4);
v_synthPendingDepth_500_ = lean_ctor_get(v_a_466_, 5);
v_customCanUnfoldPredicate_x3f_501_ = lean_ctor_get(v_a_466_, 6);
v_univApprox_502_ = lean_ctor_get_uint8(v_a_466_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_503_ = lean_ctor_get_uint8(v_a_466_, sizeof(void*)*7 + 2);
v_cacheInferType_504_ = lean_ctor_get_uint8(v_a_466_, sizeof(void*)*7 + 3);
v___x_505_ = 0;
if (v_isShared_494_ == 0)
{
v___x_507_ = v___x_493_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 0, v_foApprox_472_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 1, v_ctxApprox_473_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 2, v_quasiPatternApprox_474_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 3, v_constApprox_475_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 4, v_isDefEqStuckEx_476_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 5, v_unificationHints_477_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 6, v_proofIrrelevance_478_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 7, v_assignSyntheticOpaque_479_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 8, v_offsetCnstrs_480_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 9, v_transparency_481_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 10, v_etaStruct_482_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 11, v_univApprox_483_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 12, v_iota_484_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 13, v_beta_485_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 14, v_proj_486_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 15, v_zeta_487_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 16, v_zetaDelta_488_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 17, v_zetaUnused_489_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 18, v_zetaHave_490_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, 19, v_canUnfoldPredicateConfig_491_);
v___x_507_ = v_reuseFailAlloc_529_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
uint64_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
lean_ctor_set_uint8(v___x_507_, 20, v___x_505_);
v___x_508_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_507_);
v___x_509_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_509_, 0, v___x_507_);
lean_ctor_set_uint64(v___x_509_, sizeof(void*)*1, v___x_508_);
lean_inc(v_customCanUnfoldPredicate_x3f_501_);
lean_inc(v_synthPendingDepth_500_);
lean_inc(v_defEqCtx_x3f_499_);
lean_inc_ref(v_localInstances_498_);
lean_inc_ref(v_lctx_497_);
lean_inc(v_zetaDeltaSet_496_);
v___x_510_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v_zetaDeltaSet_496_);
lean_ctor_set(v___x_510_, 2, v_lctx_497_);
lean_ctor_set(v___x_510_, 3, v_localInstances_498_);
lean_ctor_set(v___x_510_, 4, v_defEqCtx_x3f_499_);
lean_ctor_set(v___x_510_, 5, v_synthPendingDepth_500_);
lean_ctor_set(v___x_510_, 6, v_customCanUnfoldPredicate_x3f_501_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*7, v_trackZetaDelta_495_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*7 + 1, v_univApprox_502_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*7 + 2, v_inTypeClassResolution_503_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*7 + 3, v_cacheInferType_504_);
lean_inc_ref(v_rfl_464_);
lean_inc(v_a_469_);
lean_inc_ref(v_a_468_);
lean_inc(v_a_467_);
v___x_511_ = lean_apply_5(v_rfl_464_, v___x_510_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
if (lean_ptr_tag(v___x_511_) == 0)
{
lean_dec_ref(v_prove_465_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_511_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_511_);
lean_dec_ref(v___x_511_);
return _res;
}
else
{
lean_object* v_a_512_; uint8_t v___x_513_; 
v_a_512_ = lean_ctor_get(v___x_511_, 0);
lean_inc(v_a_512_);
v___x_513_ = l_Lean_Exception_isInterrupt(v_a_512_);
if (v___x_513_ == 0)
{
uint8_t v___x_514_; 
v___x_514_ = l_Lean_Exception_isRuntime(v_a_512_);
if (v___x_514_ == 0)
{
lean_object* v___y_515_; uint8_t v___y_516_; 
lean_dec_ref_known(v___x_511_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_467_, v_a_469_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
lean_object* v___x_517_; 
lean_inc(v_a_469_);
lean_inc_ref(v_a_468_);
lean_inc(v_a_467_);
lean_inc_ref(v_a_466_);
v___x_517_ = lean_apply_5(v_prove_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
if (lean_ptr_tag(v___x_517_) == 0)
{
lean_dec(v___y_515_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_517_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_517_);
lean_dec_ref(v___x_517_);
return _res;
}
else
{
lean_object* v_a_518_; uint8_t v___x_519_; 
v_a_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_a_518_);
v___x_519_ = l_Lean_Exception_isInterrupt(v_a_518_);
if (v___x_519_ == 0)
{
uint8_t v___x_520_; 
lean_inc(v_a_518_);
v___x_520_ = l_Lean_Exception_isRuntime(v_a_518_);
if (v___x_520_ == 0)
{
lean_object* v___y_521_; uint8_t v___y_522_; 
lean_dec_ref_known(v___x_517_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_515_, v_a_467_, v_a_469_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
if (v___y_522_ == 0)
{
lean_object* v___x_523_; 
lean_dec(v___y_521_);
lean_inc(v_a_469_);
lean_inc_ref(v_a_468_);
lean_inc(v_a_467_);
lean_inc_ref(v_a_466_);
v___x_523_ = lean_apply_5(v_rfl_464_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
if (lean_ptr_tag(v___x_523_) == 0)
{
lean_dec(v_a_518_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_523_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_523_);
lean_dec_ref(v___x_523_);
return _res;
}
else
{
lean_object* v_a_524_; uint8_t v___x_525_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_524_);
v___x_525_ = l_Lean_Exception_isInterrupt(v_a_524_);
if (v___x_525_ == 0)
{
uint8_t v___x_526_; 
v___x_526_ = l_Lean_Exception_isRuntime(v_a_524_);
if (v___x_526_ == 0)
{
uint8_t v_tag_527_; 
lean_dec_ref_known(v___x_523_, 1);
v_tag_527_ = 1;
struct lean_results_1 _res = {v_a_518_, v_tag_527_};
return _res;
}
else
{
lean_dec(v_a_518_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_523_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_523_);
lean_dec_ref(v___x_523_);
return _res;
}
}
else
{
lean_dec(v_a_524_);
lean_dec(v_a_518_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_523_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_523_);
lean_dec_ref(v___x_523_);
return _res;
}
}
}
else
{
lean_dec(v_a_518_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res = {v___y_521_, v___y_522_};
return _res;
}
}
else
{
lean_dec(v_a_518_);
lean_dec(v___y_515_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_517_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_517_);
lean_dec_ref(v___x_517_);
return _res;
}
}
else
{
lean_dec(v_a_518_);
lean_dec(v___y_515_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_517_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_517_);
lean_dec_ref(v___x_517_);
return _res;
}
}
}
else
{
uint8_t v_tag_528_; 
lean_dec_ref(v_prove_465_);
lean_dec_ref(v_rfl_464_);
v_tag_528_ = 1;
struct lean_results_1 _res = {v___y_515_, v_tag_528_};
return _res;
}
}
else
{
lean_dec_ref(v_prove_465_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_511_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_511_);
lean_dec_ref(v___x_511_);
return _res;
}
}
else
{
lean_dec(v_a_512_);
lean_dec_ref(v_prove_465_);
lean_dec_ref(v_rfl_464_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_511_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_511_);
lean_dec_ref(v___x_511_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reflOrProve___boxed(lean_object* v_rfl_531_, lean_object* v_prove_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_Meta_reflOrProve(v_rfl_531_, v_prove_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(lean_object* v_x_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_){
_start:
{
lean_object* v___y_545_; uint8_t v___y_546_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_541_, v___y_543_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v___x_547_; 
lean_inc(v___y_543_);
lean_inc_ref(v___y_542_);
lean_inc(v___y_541_);
lean_inc_ref(v___y_540_);
v___x_547_ = lean_apply_5(v_x_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, lean_box(0));
if (lean_ptr_tag(v___x_547_) == 0)
{
lean_object* v_a_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_556_; 
lean_dec(v___y_545_);
v_a_548_ = lean_ctor_get(v___x_547_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_547_);
if (v_isSharedCheck_556_ == 0)
{
v___x_550_ = v___x_547_;
v_isShared_551_ = v_isSharedCheck_556_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_a_548_);
lean_dec(v___x_547_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_556_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_553_; 
if (v_isShared_551_ == 0)
{
lean_ctor_set_tag(v___x_550_, 1);
v___x_553_ = v___x_550_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_a_548_);
v___x_553_ = v_reuseFailAlloc_555_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
uint8_t v_tag_554_; 
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
}
else
{
lean_object* v_a_557_; uint8_t v___x_558_; 
v_a_557_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_a_557_);
lean_dec_ref_known(v___x_547_, 1);
v___x_558_ = l_Lean_Exception_isInterrupt(v_a_557_);
if (v___x_558_ == 0)
{
uint8_t v___x_559_; 
lean_inc(v_a_557_);
v___x_559_ = l_Lean_Exception_isRuntime(v_a_557_);
if (v___x_559_ == 0)
{
lean_object* v___y_560_; uint8_t v___y_561_; 
lean_dec(v_a_557_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_545_, v___y_541_, v___y_543_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
if (v___y_561_ == 0)
{
lean_object* v___x_562_; uint8_t v_tag_563_; 
lean_dec(v___y_560_);
v___x_562_ = lean_box(0);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
else
{
uint8_t v_tag_564_; 
v_tag_564_ = 1;
struct lean_results_1 _res = {v___y_560_, v_tag_564_};
return _res;
}
}
else
{
uint8_t v_tag_565_; 
lean_dec(v___y_545_);
v_tag_565_ = 1;
struct lean_results_1 _res = {v_a_557_, v_tag_565_};
return _res;
}
}
else
{
uint8_t v_tag_566_; 
lean_dec(v___y_545_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v_a_557_, v_tag_566_};
return _res;
}
}
}
else
{
uint8_t v_tag_567_; 
lean_dec_ref(v_x_539_);
v_tag_567_ = 1;
struct lean_results_1 _res = {v___y_545_, v_tag_567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg___boxed(lean_object* v_x_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(v_x_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0(lean_object* v_00_u03b1_575_, lean_object* v_x_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(v_x_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___boxed(lean_object* v_00_u03b1_584_, lean_object* v_x_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0(v_00_u03b1_584_, v_x_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v_res_591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_591_, 0, _res.v0);
}
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
return v_res_591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq___lam__0(lean_object* v_mvarId_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v___y_605_; uint8_t v___y_606_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_600_, v___y_601_, v___y_602_, v___y_603_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_607_ = ((lean_object*)(l_Lean_MVarId_heqOfEq___lam__0___closed__1));
v___x_608_ = lean_box(0);
v___x_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_609_, 0, v___y_605_);
lean_ctor_set(v___x_609_, 1, v___x_608_);
v___x_610_ = l_Lean_mkConst(v___x_607_, v___x_609_);
v___x_611_ = ((lean_object*)(l_Lean_MVarId_heqOfEq___lam__0___closed__2));
v___x_612_ = lean_box(0);
return l_Lean_MVarId_apply(v_mvarId_599_, v___x_610_, v___x_611_, v___x_612_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
}
else
{
uint8_t v_tag_615_; 
lean_dec(v_mvarId_599_);
v_tag_615_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_615_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___lam__0___boxed(lean_object* v_mvarId_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_res_622_; 
{
struct lean_results_1 _res = l_Lean_MVarId_heqOfEq___lam__0(v_mvarId_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v_res_622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_622_, 0, _res.v0);
}
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
return v_res_622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq___lam__1(lean_object* v___f_623_, lean_object* v_mvarId_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v___y_630_; uint8_t v___y_631_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(v___f_623_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
if (lean_obj_tag(v___y_630_) == 1)
{
lean_object* v_val_632_; 
v_val_632_ = lean_ctor_get(v___y_630_, 0);
lean_inc(v_val_632_);
lean_dec_ref_known(v___y_630_, 1);
if (lean_obj_tag(v_val_632_) == 1)
{
lean_object* v_tail_633_; 
v_tail_633_ = lean_ctor_get(v_val_632_, 1);
if (lean_obj_tag(v_tail_633_) == 0)
{
lean_object* v_head_634_; uint8_t v_tag_635_; 
lean_dec(v_mvarId_624_);
v_head_634_ = lean_ctor_get(v_val_632_, 0);
lean_inc(v_head_634_);
lean_dec_ref_known(v_val_632_, 2);
v_tag_635_ = 0;
struct lean_results_1 _res = {v_head_634_, v_tag_635_};
return _res;
}
else
{
uint8_t v_tag_636_; 
lean_dec_ref_known(v_val_632_, 2);
v_tag_636_ = 0;
struct lean_results_1 _res = {v_mvarId_624_, v_tag_636_};
return _res;
}
}
else
{
uint8_t v_tag_637_; 
lean_dec(v_val_632_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v_mvarId_624_, v_tag_637_};
return _res;
}
}
else
{
uint8_t v_tag_638_; 
lean_dec(v___y_630_);
v_tag_638_ = 0;
struct lean_results_1 _res = {v_mvarId_624_, v_tag_638_};
return _res;
}
}
else
{
uint8_t v_tag_639_; 
lean_dec(v_mvarId_624_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_639_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___lam__1___boxed(lean_object* v___f_640_, lean_object* v_mvarId_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
lean_object* v_res_647_; 
{
struct lean_results_1 _res = l_Lean_MVarId_heqOfEq___lam__1(v___f_640_, v_mvarId_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v_res_647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_647_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
return v_res_647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_heqOfEq(lean_object* v_mvarId_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
lean_object* v___f_654_; lean_object* v___f_655_; 
lean_inc_n(v_mvarId_648_, 2);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_MVarId_heqOfEq___lam__0___boxed), 6, 1);
lean_closure_set(v___f_654_, 0, v_mvarId_648_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_MVarId_heqOfEq___lam__1___boxed), 7, 2);
lean_closure_set(v___f_655_, 0, v___f_654_);
lean_closure_set(v___f_655_, 1, v_mvarId_648_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_648_, v___f_655_, v_a_649_, v_a_650_, v_a_651_, v_a_652_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_heqOfEq___boxed(lean_object* v_mvarId_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
lean_object* v_res_664_; 
{
struct lean_results_1 _res = l_Lean_MVarId_heqOfEq(v_mvarId_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_);
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
return v_res_664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eqOfHEq___lam__0(lean_object* v_mvarId_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v___y_674_; uint8_t v___y_675_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_669_, v___y_670_, v___y_671_, v___y_672_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_676_ = ((lean_object*)(l_Lean_MVarId_eqOfHEq___lam__0___closed__1));
v___x_677_ = lean_box(0);
v___x_678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_678_, 0, v___y_674_);
lean_ctor_set(v___x_678_, 1, v___x_677_);
v___x_679_ = l_Lean_mkConst(v___x_676_, v___x_678_);
v___x_680_ = ((lean_object*)(l_Lean_MVarId_heqOfEq___lam__0___closed__2));
v___x_681_ = lean_box(0);
return l_Lean_MVarId_apply(v_mvarId_668_, v___x_679_, v___x_680_, v___x_681_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
}
else
{
uint8_t v_tag_684_; 
lean_dec(v_mvarId_668_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_674_, v_tag_684_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_eqOfHEq___lam__0___boxed(lean_object* v_mvarId_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v_res_691_; 
{
struct lean_results_1 _res = l_Lean_MVarId_eqOfHEq___lam__0(v_mvarId_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eqOfHEq(lean_object* v_mvarId_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v___f_698_; lean_object* v___f_699_; 
lean_inc_n(v_mvarId_692_, 2);
v___f_698_ = lean_alloc_closure((void*)(l_Lean_MVarId_eqOfHEq___lam__0___boxed), 6, 1);
lean_closure_set(v___f_698_, 0, v_mvarId_692_);
v___f_699_ = lean_alloc_closure((void*)(l_Lean_MVarId_heqOfEq___lam__1___boxed), 7, 2);
lean_closure_set(v___f_699_, 0, v___f_698_);
lean_closure_set(v___f_699_, 1, v_mvarId_692_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_692_, v___f_699_, v_a_693_, v_a_694_, v_a_695_, v_a_696_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_eqOfHEq___boxed(lean_object* v_mvarId_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
{
struct lean_results_1 _res = l_Lean_MVarId_eqOfHEq(v_mvarId_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v_a_706_);
lean_dec_ref(v_a_705_);
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl___lam__0(lean_object* v_mvarId_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v___y_719_; uint8_t v___y_720_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_721_ = ((lean_object*)(l_Lean_MVarId_hrefl___lam__0___closed__1));
v___x_722_ = lean_box(0);
v___x_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_723_, 0, v___y_719_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = l_Lean_mkConst(v___x_721_, v___x_723_);
v___x_725_ = ((lean_object*)(l_Lean_MVarId_heqOfEq___lam__0___closed__2));
v___x_726_ = lean_box(0);
return l_Lean_MVarId_apply(v_mvarId_713_, v___x_724_, v___x_725_, v___x_726_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
}
else
{
uint8_t v_tag_729_; 
lean_dec(v_mvarId_713_);
v_tag_729_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___lam__0___boxed(lean_object* v_mvarId_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_res_736_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hrefl___lam__0(v_mvarId_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
return v_res_736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl___lam__1(lean_object* v_mvarId_740_, lean_object* v___f_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v___y_753_; uint8_t v___y_754_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_heqOfEq_spec__0___redArg(v___f_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
v___y_753_ = _res.v0;
v___y_754_ = _res.v1;
}
if (v___y_754_ == 0)
{
if (lean_obj_tag(v___y_753_) == 1)
{
lean_object* v_val_755_; 
v_val_755_ = lean_ctor_get(v___y_753_, 0);
lean_inc(v_val_755_);
lean_dec_ref_known(v___y_753_, 1);
if (lean_obj_tag(v_val_755_) == 0)
{
lean_object* v___x_756_; uint8_t v_tag_757_; 
lean_dec(v_mvarId_740_);
v___x_756_ = lean_box(0);
v_tag_757_ = 0;
struct lean_results_1 _res = {v___x_756_, v_tag_757_};
return _res;
}
else
{
lean_dec(v_val_755_);
goto v___jp_747_;
}
}
else
{
lean_dec(v___y_753_);
goto v___jp_747_;
}
}
else
{
uint8_t v_tag_758_; 
lean_dec(v_mvarId_740_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_753_, v_tag_758_};
return _res;
}
v___jp_747_:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_748_ = ((lean_object*)(l_Lean_MVarId_hrefl___lam__1___closed__1));
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v_mvarId_740_);
v___x_750_ = lean_box(0);
return l_Lean_Meta_throwTacticEx___redArg(v___x_748_, v___x_749_, v___x_750_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___lam__1___boxed(lean_object* v_mvarId_759_, lean_object* v___f_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hrefl___lam__1(v_mvarId_759_, v___f_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
return v_res_766_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_hrefl(lean_object* v_mvarId_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v___f_773_; lean_object* v___f_774_; 
lean_inc_n(v_mvarId_767_, 2);
v___f_773_ = lean_alloc_closure((void*)(l_Lean_MVarId_hrefl___lam__0___boxed), 6, 1);
lean_closure_set(v___f_773_, 0, v_mvarId_767_);
v___f_774_ = lean_alloc_closure((void*)(l_Lean_MVarId_hrefl___lam__1___boxed), 7, 2);
lean_closure_set(v___f_774_, 0, v_mvarId_767_);
lean_closure_set(v___f_774_, 1, v___f_773_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_refl_spec__2___redArg(v_mvarId_767_, v___f_774_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_hrefl___boxed(lean_object* v_mvarId_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l_Lean_MVarId_hrefl(v_mvarId_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
return v_res_783_;
}
}
lean_object* runtime_initialize_Lean_Meta_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Refl(builtin);
}
#ifdef __cplusplus
}
#endif
