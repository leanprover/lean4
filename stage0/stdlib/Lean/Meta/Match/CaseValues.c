// Lean compiler output
// Module: Lean.Meta.Match.CaseValues
// Imports: public import Lean.Meta.Basic public import Lean.Meta.Tactic.FVarSubst import Lean.Meta.Tactic.Subst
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_appendTagSuffix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClearMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introSubstEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_intro1__(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "caseValue"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 144, 12, 65, 131, 233, 76, 239)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4;
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedCaseValuesSubgoal_default = (const lean_object*)&l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedCaseValuesSubgoal = (const lean_object*)&l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "caseValues"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(197, 31, 83, 94, 219, 75, 195, 44)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "list of values must not be empty"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__4 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__5 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "case"};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__6_value),LEAN_SCALAR_PTR_LITERAL(201, 154, 204, 143, 225, 235, 23, 70)}};
static const lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__7 = (const lean_object*)&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseValues(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_caseValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_39_, lean_object* v_x_40_, lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_ks_43_; lean_object* v_vs_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_68_; 
v_ks_43_ = lean_ctor_get(v_x_39_, 0);
v_vs_44_ = lean_ctor_get(v_x_39_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_68_ == 0)
{
v___x_46_ = v_x_39_;
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_vs_44_);
lean_inc(v_ks_43_);
lean_dec(v_x_39_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_array_get_size(v_ks_43_);
v___x_49_ = lean_nat_dec_lt(v_x_40_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
lean_dec(v_x_40_);
v___x_50_ = lean_array_push(v_ks_43_, v_x_41_);
v___x_51_ = lean_array_push(v_vs_44_, v_x_42_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_51_);
lean_ctor_set(v___x_46_, 0, v___x_50_);
v___x_53_ = v___x_46_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v___x_51_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
else
{
lean_object* v_k_x27_55_; uint8_t v___x_56_; 
v_k_x27_55_ = lean_array_fget_borrowed(v_ks_43_, v_x_40_);
v___x_56_ = l_Lean_instBEqMVarId_beq(v_x_41_, v_k_x27_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_58_; 
if (v_isShared_47_ == 0)
{
v___x_58_ = v___x_46_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_ks_43_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_vs_44_);
v___x_58_ = v_reuseFailAlloc_62_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = lean_nat_add(v_x_40_, v___x_59_);
lean_dec(v_x_40_);
v_x_39_ = v___x_58_;
v_x_40_ = v___x_60_;
goto _start;
}
}
else
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_63_ = lean_array_fset(v_ks_43_, v_x_40_, v_x_41_);
v___x_64_ = lean_array_fset(v_vs_44_, v_x_40_, v_x_42_);
lean_dec(v_x_40_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_64_);
lean_ctor_set(v___x_46_, 0, v___x_63_);
v___x_66_ = v___x_46_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_64_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_69_, lean_object* v_k_70_, lean_object* v_v_71_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_69_, v___x_72_, v_k_70_, v_v_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(lean_object* v_x_75_, size_t v_x_76_, size_t v_x_77_, lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_ptr_tag(v_x_75_) == 0)
{
lean_object* v_es_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v_j_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_es_80_ = lean_ctor_get(v_x_75_, 0);
v___x_81_ = ((size_t)31ULL);
v___x_82_ = lean_usize_land(v_x_76_, v___x_81_);
v_j_83_ = lean_usize_to_nat(v___x_82_);
v___x_84_ = lean_array_get_size(v_es_80_);
v___x_85_ = lean_nat_dec_lt(v_j_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_dec(v_j_83_);
lean_dec(v_x_79_);
lean_dec(v_x_78_);
return v_x_75_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_125_; 
lean_inc_ref(v_es_80_);
v_isSharedCheck_125_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_125_ == 0)
{
lean_object* v_unused_126_; 
v_unused_126_ = lean_ctor_get(v_x_75_, 0);
lean_dec(v_unused_126_);
v___x_87_ = v_x_75_;
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_x_75_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_xs_89_; lean_object* v_v_90_; lean_object* v___x_91_; lean_object* v_xs_x27_92_; lean_object* v___y_94_; 
v_xs_89_ = lean_ensure_exclusive_array(v_es_80_);
v_v_90_ = lean_array_fget_borrowed(v_xs_89_, v_j_83_);
v___x_91_ = lean_box(0);
v_xs_x27_92_ = lean_array_fset_exclusive_no_dec(v_xs_89_, v_j_83_, v___x_91_);
switch(lean_obj_tag(v_v_90_))
{
case 0:
{
lean_object* v_key_99_; lean_object* v_val_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_110_; 
v_key_99_ = lean_ctor_get(v_v_90_, 0);
v_val_100_ = lean_ctor_get(v_v_90_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_110_ == 0)
{
v___x_102_ = v_v_90_;
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_val_100_);
lean_inc(v_key_99_);
lean_dec(v_v_90_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint8_t v___x_104_; 
v___x_104_ = l_Lean_instBEqMVarId_beq(v_x_78_, v_key_99_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_del_object(v___x_102_);
v___x_105_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_99_, v_val_100_, v_x_78_, v_x_79_);
v___x_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___y_94_ = v___x_106_;
goto v___jp_93_;
}
else
{
lean_object* v___x_108_; 
lean_dec(v_val_100_);
lean_dec(v_key_99_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v_x_79_);
lean_ctor_set(v___x_102_, 0, v_x_78_);
v___x_108_ = v___x_102_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_x_78_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_x_79_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
v___y_94_ = v___x_108_;
goto v___jp_93_;
}
}
}
}
case 1:
{
lean_object* v_node_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_123_; 
v_node_111_ = lean_ctor_get(v_v_90_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_123_ == 0)
{
v___x_113_ = v_v_90_;
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_node_111_);
lean_dec(v_v_90_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_115_ = ((size_t)5ULL);
v___x_116_ = lean_usize_shift_right(v_x_76_, v___x_115_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_add(v_x_77_, v___x_117_);
v___x_119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(v_node_111_, v___x_116_, v___x_118_, v_x_78_, v_x_79_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_121_ = v___x_113_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
v___y_94_ = v___x_121_;
goto v___jp_93_;
}
}
}
case 2:
{
lean_object* v___x_124_; 
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v_x_78_);
lean_ctor_set(v___x_124_, 1, v_x_79_);
v___y_94_ = v___x_124_;
goto v___jp_93_;
}
default: LEAN_UNREACHABLE();
}
v___jp_93_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_array_fset(v_xs_x27_92_, v_j_83_, v___y_94_);
lean_dec(v_j_83_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_95_);
v___x_97_ = v___x_87_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
else
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_146_; 
v_ks_127_ = lean_ctor_get(v_x_75_, 0);
v_vs_128_ = lean_ctor_get(v_x_75_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_146_ == 0)
{
v___x_130_ = v_x_75_;
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_75_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_vs_128_);
v___x_133_ = v_reuseFailAlloc_145_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v_newNode_134_; size_t v___x_135_; uint8_t v___x_136_; 
v_newNode_134_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3___redArg(v___x_133_, v_x_78_, v_x_79_);
v___x_135_ = ((size_t)7ULL);
v___x_136_ = lean_usize_dec_le(v___x_135_, v_x_77_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_134_);
v___x_138_ = lean_unsigned_to_nat(4u);
v___x_139_ = lean_nat_dec_lt(v___x_137_, v___x_138_);
lean_dec(v___x_137_);
if (v___x_139_ == 0)
{
lean_object* v_ks_140_; lean_object* v_vs_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_ks_140_ = lean_ctor_get(v_newNode_134_, 0);
lean_inc_ref(v_ks_140_);
v_vs_141_ = lean_ctor_get(v_newNode_134_, 1);
lean_inc_ref(v_vs_141_);
lean_dec_ref(v_newNode_134_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg(v_x_77_, v_ks_140_, v_vs_141_, v___x_142_, v___x_143_);
lean_dec_ref(v_vs_141_);
lean_dec_ref(v_ks_140_);
return v___x_144_;
}
else
{
return v_newNode_134_;
}
}
else
{
return v_newNode_134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_147_, lean_object* v_keys_148_, lean_object* v_vals_149_, lean_object* v_i_150_, lean_object* v_entries_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_keys_148_);
v___x_153_ = lean_nat_dec_lt(v_i_150_, v___x_152_);
if (v___x_153_ == 0)
{
lean_dec(v_i_150_);
return v_entries_151_;
}
else
{
lean_object* v_k_154_; lean_object* v_v_155_; uint64_t v___x_156_; size_t v_h_157_; size_t v___x_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v_h_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_k_154_ = lean_array_fget_borrowed(v_keys_148_, v_i_150_);
v_v_155_ = lean_array_fget_borrowed(v_vals_149_, v_i_150_);
v___x_156_ = l_Lean_instHashableMVarId_hash(v_k_154_);
v_h_157_ = lean_uint64_to_usize(v___x_156_);
v___x_158_ = ((size_t)5ULL);
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_sub(v_depth_147_, v___x_160_);
v___x_162_ = lean_usize_mul(v___x_158_, v___x_161_);
v_h_163_ = lean_usize_shift_right(v_h_157_, v___x_162_);
v___x_164_ = lean_nat_add(v_i_150_, v___x_159_);
lean_dec(v_i_150_);
lean_inc(v_v_155_);
lean_inc(v_k_154_);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(v_entries_151_, v_h_163_, v_depth_147_, v_k_154_, v_v_155_);
v_i_150_ = v___x_164_;
v_entries_151_ = v___x_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_167_, lean_object* v_keys_168_, lean_object* v_vals_169_, lean_object* v_i_170_, lean_object* v_entries_171_){
_start:
{
size_t v_depth_boxed_172_; lean_object* v_res_173_; 
v_depth_boxed_172_ = lean_unbox_usize(v_depth_167_);
lean_dec(v_depth_167_);
v_res_173_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_172_, v_keys_168_, v_vals_169_, v_i_170_, v_entries_171_);
lean_dec_ref(v_vals_169_);
lean_dec_ref(v_keys_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_174_, lean_object* v_x_175_, lean_object* v_x_176_, lean_object* v_x_177_, lean_object* v_x_178_){
_start:
{
size_t v_x_1889__boxed_179_; size_t v_x_1890__boxed_180_; lean_object* v_res_181_; 
v_x_1889__boxed_179_ = lean_unbox_usize(v_x_175_);
lean_dec(v_x_175_);
v_x_1890__boxed_180_ = lean_unbox_usize(v_x_176_);
lean_dec(v_x_176_);
v_res_181_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(v_x_174_, v_x_1889__boxed_179_, v_x_1890__boxed_180_, v_x_177_, v_x_178_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0___redArg(lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
uint64_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; 
v___x_185_ = l_Lean_instHashableMVarId_hash(v_x_183_);
v___x_186_ = lean_uint64_to_usize(v___x_185_);
v___x_187_ = ((size_t)1ULL);
v___x_188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(v_x_182_, v___x_186_, v___x_187_, v_x_183_, v_x_184_);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg(lean_object* v_mvarId_189_, lean_object* v_val_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_mctx_194_; lean_object* v_cache_195_; lean_object* v_zetaDeltaFVarIds_196_; lean_object* v_postponed_197_; lean_object* v_diag_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_227_; 
v___x_193_ = lean_st_ref_take(v___y_191_);
v_mctx_194_ = lean_ctor_get(v___x_193_, 0);
v_cache_195_ = lean_ctor_get(v___x_193_, 1);
v_zetaDeltaFVarIds_196_ = lean_ctor_get(v___x_193_, 2);
v_postponed_197_ = lean_ctor_get(v___x_193_, 3);
v_diag_198_ = lean_ctor_get(v___x_193_, 4);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_227_ == 0)
{
v___x_200_ = v___x_193_;
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_diag_198_);
lean_inc(v_postponed_197_);
lean_inc(v_zetaDeltaFVarIds_196_);
lean_inc(v_cache_195_);
lean_inc(v_mctx_194_);
lean_dec(v___x_193_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v_depth_202_; lean_object* v_levelAssignDepth_203_; lean_object* v_lmvarCounter_204_; lean_object* v_mvarCounter_205_; lean_object* v_lDecls_206_; lean_object* v_decls_207_; lean_object* v_userNames_208_; lean_object* v_lAssignment_209_; lean_object* v_eAssignment_210_; lean_object* v_dAssignment_211_; lean_object* v_instanceTypedMVars_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_226_; 
v_depth_202_ = lean_ctor_get(v_mctx_194_, 0);
v_levelAssignDepth_203_ = lean_ctor_get(v_mctx_194_, 1);
v_lmvarCounter_204_ = lean_ctor_get(v_mctx_194_, 2);
v_mvarCounter_205_ = lean_ctor_get(v_mctx_194_, 3);
v_lDecls_206_ = lean_ctor_get(v_mctx_194_, 4);
v_decls_207_ = lean_ctor_get(v_mctx_194_, 5);
v_userNames_208_ = lean_ctor_get(v_mctx_194_, 6);
v_lAssignment_209_ = lean_ctor_get(v_mctx_194_, 7);
v_eAssignment_210_ = lean_ctor_get(v_mctx_194_, 8);
v_dAssignment_211_ = lean_ctor_get(v_mctx_194_, 9);
v_instanceTypedMVars_212_ = lean_ctor_get(v_mctx_194_, 10);
v_isSharedCheck_226_ = !lean_is_exclusive(v_mctx_194_);
if (v_isSharedCheck_226_ == 0)
{
v___x_214_ = v_mctx_194_;
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_instanceTypedMVars_212_);
lean_inc(v_dAssignment_211_);
lean_inc(v_eAssignment_210_);
lean_inc(v_lAssignment_209_);
lean_inc(v_userNames_208_);
lean_inc(v_decls_207_);
lean_inc(v_lDecls_206_);
lean_inc(v_mvarCounter_205_);
lean_inc(v_lmvarCounter_204_);
lean_inc(v_levelAssignDepth_203_);
lean_inc(v_depth_202_);
lean_dec(v_mctx_194_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_216_ = lean_box(0);
v___x_217_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0___redArg(v_eAssignment_210_, v_mvarId_189_, v_val_190_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 8, v___x_217_);
v___x_219_ = v___x_214_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_depth_202_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_levelAssignDepth_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_lmvarCounter_204_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_mvarCounter_205_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_lDecls_206_);
lean_ctor_set(v_reuseFailAlloc_225_, 5, v_decls_207_);
lean_ctor_set(v_reuseFailAlloc_225_, 6, v_userNames_208_);
lean_ctor_set(v_reuseFailAlloc_225_, 7, v_lAssignment_209_);
lean_ctor_set(v_reuseFailAlloc_225_, 8, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_225_, 9, v_dAssignment_211_);
lean_ctor_set(v_reuseFailAlloc_225_, 10, v_instanceTypedMVars_212_);
v___x_219_ = v_reuseFailAlloc_225_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 0, v___x_219_);
v___x_221_ = v___x_200_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_cache_195_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_zetaDeltaFVarIds_196_);
lean_ctor_set(v_reuseFailAlloc_224_, 3, v_postponed_197_);
lean_ctor_set(v_reuseFailAlloc_224_, 4, v_diag_198_);
v___x_221_ = v_reuseFailAlloc_224_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; uint8_t v_tag_223_; 
v___x_222_ = lean_st_ref_put(v___y_191_, v___x_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_223_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg___boxed(lean_object* v_mvarId_228_, lean_object* v_val_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg(v_mvarId_228_, v_val_229_, v___y_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v___y_230_);
return v_res_232_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_239_ = lean_box(0);
v___x_240_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__3));
v___x_241_ = l_Lean_mkConst(v___x_240_, v___x_239_);
return v___x_241_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_245_ = lean_box(0);
v___x_246_ = lean_unsigned_to_nat(5u);
v___x_247_ = lean_mk_empty_array_with_capacity(v___x_246_);
v___x_248_ = lean_array_push(v___x_247_, v___x_245_);
return v___x_248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0(lean_object* v_mvarId_249_, lean_object* v_value_250_, lean_object* v_fvarId_251_, lean_object* v_hName_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v___y_258_; uint8_t v___y_259_; 
lean_inc(v_mvarId_249_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_249_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
if (v___y_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v___x_260_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__1));
lean_inc(v_mvarId_249_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_249_, v___x_260_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_object* v___y_263_; uint8_t v___y_264_; 
lean_dec(v___y_261_);
lean_inc(v_mvarId_249_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_249_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
lean_object* v___y_265_; uint8_t v___y_266_; 
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_value_250_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v___x_267_ = l_Lean_mkFVar(v_fvarId_251_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_267_, v___y_265_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___y_275_; uint8_t v___y_276_; 
v___x_270_ = lean_obj_once(&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4, &l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4_once, _init_l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__4);
lean_inc_n(v___y_268_, 2);
v___x_271_ = l_Lean_Expr_app___override(v___x_270_, v___y_268_);
v___x_272_ = 0;
lean_inc(v___y_263_);
lean_inc(v_hName_252_);
v___x_273_ = l_Lean_mkForall(v_hName_252_, v___x_272_, v___y_268_, v___y_263_);
v___x_274_ = l_Lean_mkForall(v_hName_252_, v___x_272_, v___x_271_, v___y_263_);
lean_inc(v___y_258_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_273_, v___y_258_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
lean_object* v___y_277_; uint8_t v___y_278_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_274_, v___y_258_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
if (v___y_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_289_; uint8_t v___y_290_; 
v___x_279_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__6));
v___x_280_ = lean_box(0);
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v___y_268_);
lean_inc(v___y_275_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v___y_275_);
lean_inc(v___y_277_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___y_277_);
v___x_284_ = lean_obj_once(&l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7, &l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7_once, _init_l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___closed__7);
v___x_285_ = lean_array_push(v___x_284_, v___x_281_);
v___x_286_ = lean_array_push(v___x_285_, v___x_280_);
v___x_287_ = lean_array_push(v___x_286_, v___x_282_);
v___x_288_ = lean_array_push(v___x_287_, v___x_283_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_279_, v___x_288_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v___y_291_; uint8_t v___y_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v_tag_296_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg(v_mvarId_249_, v___y_289_, v___y_254_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
lean_dec(v___y_291_);
v___x_293_ = l_Lean_Expr_mvarId_x21(v___y_275_);
lean_dec(v___y_275_);
v___x_294_ = l_Lean_Expr_mvarId_x21(v___y_277_);
lean_dec(v___y_277_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v_tag_296_ = 0;
struct lean_results_1 _res = {v___x_295_, v_tag_296_};
return _res;
}
else
{
uint8_t v_tag_297_; 
lean_dec(v___y_277_);
lean_dec(v___y_275_);
lean_dec(v_mvarId_249_);
v_tag_297_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_297_};
return _res;
}
}
else
{
uint8_t v_tag_298_; 
lean_dec(v___y_275_);
lean_dec(v___y_268_);
lean_dec(v_mvarId_249_);
v_tag_298_ = 1;
struct lean_results_1 _res = {v___y_277_, v_tag_298_};
return _res;
}
}
else
{
uint8_t v_tag_299_; 
lean_dec_ref(v___x_274_);
lean_dec(v___y_268_);
lean_dec(v___y_258_);
lean_dec(v_mvarId_249_);
v_tag_299_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_299_};
return _res;
}
}
else
{
uint8_t v_tag_300_; 
lean_dec(v___y_263_);
lean_dec(v___y_258_);
lean_dec(v_hName_252_);
lean_dec(v_mvarId_249_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_300_};
return _res;
}
}
else
{
uint8_t v_tag_301_; 
lean_dec(v___y_263_);
lean_dec(v___y_258_);
lean_dec(v_hName_252_);
lean_dec(v_fvarId_251_);
lean_dec(v_mvarId_249_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_301_};
return _res;
}
}
else
{
uint8_t v_tag_302_; 
lean_dec(v___y_258_);
lean_dec(v_hName_252_);
lean_dec(v_fvarId_251_);
lean_dec_ref(v_value_250_);
lean_dec(v_mvarId_249_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_263_, v_tag_302_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v___y_258_);
lean_dec(v_hName_252_);
lean_dec(v_fvarId_251_);
lean_dec_ref(v_value_250_);
lean_dec(v_mvarId_249_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_303_};
return _res;
}
}
else
{
uint8_t v_tag_304_; 
lean_dec(v_hName_252_);
lean_dec(v_fvarId_251_);
lean_dec_ref(v_value_250_);
lean_dec(v_mvarId_249_);
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_258_, v_tag_304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___boxed(lean_object* v_mvarId_305_, lean_object* v_value_306_, lean_object* v_fvarId_307_, lean_object* v_hName_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0(v_mvarId_305_, v_value_306_, v_fvarId_307_, v_hName_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue(lean_object* v_mvarId_315_, lean_object* v_fvarId_316_, lean_object* v_value_317_, lean_object* v_hName_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___f_324_; 
lean_inc(v_mvarId_315_);
v___f_324_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___lam__0___boxed), 9, 4);
lean_closure_set(v___f_324_, 0, v_mvarId_315_);
lean_closure_set(v___f_324_, 1, v_value_317_);
lean_closure_set(v___f_324_, 2, v_fvarId_316_);
lean_closure_set(v___f_324_, 3, v_hName_318_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__1___redArg(v_mvarId_315_, v___f_324_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue___boxed(lean_object* v_mvarId_327_, lean_object* v_fvarId_328_, lean_object* v_value_329_, lean_object* v_hName_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue(v_mvarId_327_, v_fvarId_328_, v_value_329_, v_hName_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
return v_res_336_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0(lean_object* v_mvarId_337_, lean_object* v_val_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___redArg(v_mvarId_337_, v_val_338_, v___y_340_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0___boxed(lean_object* v_mvarId_346_, lean_object* v_val_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0(v_mvarId_346_, v_val_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0(lean_object* v_00_u03b2_354_, lean_object* v_x_355_, lean_object* v_x_356_, lean_object* v_x_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0___redArg(v_x_355_, v_x_356_, v_x_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_359_, lean_object* v_x_360_, size_t v_x_361_, size_t v_x_362_, lean_object* v_x_363_, lean_object* v_x_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___redArg(v_x_360_, v_x_361_, v_x_362_, v_x_363_, v_x_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
size_t v_x_2326__boxed_372_; size_t v_x_2327__boxed_373_; lean_object* v_res_374_; 
v_x_2326__boxed_372_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_x_2327__boxed_373_ = lean_unbox_usize(v_x_369_);
lean_dec(v_x_369_);
v_res_374_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2(v_00_u03b2_366_, v_x_367_, v_x_2326__boxed_372_, v_x_2327__boxed_373_, v_x_370_, v_x_371_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_375_, lean_object* v_n_376_, lean_object* v_k_377_, lean_object* v_v_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3___redArg(v_n_376_, v_k_377_, v_v_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_380_, size_t v_depth_381_, lean_object* v_keys_382_, lean_object* v_vals_383_, lean_object* v_heq_384_, lean_object* v_i_385_, lean_object* v_entries_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_381_, v_keys_382_, v_vals_383_, v_i_385_, v_entries_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_388_, lean_object* v_depth_389_, lean_object* v_keys_390_, lean_object* v_vals_391_, lean_object* v_heq_392_, lean_object* v_i_393_, lean_object* v_entries_394_){
_start:
{
size_t v_depth_boxed_395_; lean_object* v_res_396_; 
v_depth_boxed_395_ = lean_unbox_usize(v_depth_389_);
lean_dec(v_depth_389_);
v_res_396_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_388_, v_depth_boxed_395_, v_keys_390_, v_vals_391_, v_heq_392_, v_i_393_, v_entries_394_);
lean_dec_ref(v_vals_391_);
lean_dec_ref(v_keys_390_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_397_, lean_object* v_x_398_, lean_object* v_x_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_398_, v_x_399_, v_x_400_, v_x_401_);
return v___x_402_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop(lean_object* v_fvarId_424_, lean_object* v_hNamePrefix_425_, uint8_t v_needHyps_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
if (!lean_is_scalar(v_a_429_))
{
lean_object* v_head_442_; lean_object* v_tail_443_; lean_object* v___x_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
v_head_442_ = lean_ctor_get(v_a_429_, 0);
lean_inc(v_head_442_);
v_tail_443_ = lean_ctor_get(v_a_429_, 1);
lean_inc(v_tail_443_);
lean_dec_ref_known(v_a_429_, 2);
lean_inc(v_a_427_);
lean_inc(v_hNamePrefix_425_);
v___x_444_ = lean_name_append_index_after(v_hNamePrefix_425_, v_a_427_);
lean_inc(v_fvarId_424_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValue(v_a_428_, v_fvarId_424_, v_head_442_, v___x_444_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
lean_object* v_fst_447_; lean_object* v_snd_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_fst_447_ = lean_ctor_get(v___y_445_, 0);
lean_inc_n(v_fst_447_, 2);
v_snd_448_ = lean_ctor_get(v___y_445_, 1);
lean_inc(v_snd_448_);
lean_dec(v___y_445_);
v___x_449_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__7));
lean_inc(v_a_427_);
v___x_450_ = lean_name_append_index_after(v___x_449_, v_a_427_);
{
struct lean_results_1 _res = l_Lean_Meta_appendTagSuffix(v_fst_447_, v___x_450_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
lean_dec(v___x_450_);
if (v___y_452_ == 0)
{
lean_object* v___y_453_; uint8_t v___y_454_; 
lean_dec(v___y_451_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClearMany(v_fst_447_, v_a_430_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
uint8_t v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v___x_455_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq(v___y_453_, v___x_455_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v_fst_458_; lean_object* v_snd_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v_fst_464_; lean_object* v_snd_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; 
v_fst_458_ = lean_ctor_get(v___y_456_, 0);
lean_inc(v_fst_458_);
v_snd_459_ = lean_ctor_get(v___y_456_, 1);
lean_inc(v_snd_459_);
lean_dec(v___y_456_);
v___x_460_ = ((lean_object*)(l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0));
v___x_461_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_461_, 0, v_snd_459_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
lean_ctor_set(v___x_461_, 2, v_fst_458_);
v___x_462_ = lean_array_push(v_a_431_, v___x_461_);
if (v_needHyps_426_ == 0)
{
lean_object* v___y_484_; uint8_t v___y_485_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro1__(v_snd_448_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
v_fst_464_ = v_a_430_;
v_snd_465_ = v___y_484_;
v___y_466_ = v_a_432_;
v___y_467_ = v_a_433_;
v___y_468_ = v_a_434_;
v___y_469_ = v_a_435_;
goto v___jp_463_;
}
else
{
uint8_t v_tag_486_; 
lean_dec_ref(v___x_462_);
lean_dec(v_tail_443_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_486_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_486_};
return _res;
}
}
else
{
lean_object* v___y_487_; uint8_t v___y_488_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_snd_448_, v_needHyps_426_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v_fst_489_; lean_object* v_snd_490_; lean_object* v___x_491_; 
v_fst_489_ = lean_ctor_get(v___y_487_, 0);
lean_inc(v_fst_489_);
v_snd_490_ = lean_ctor_get(v___y_487_, 1);
lean_inc(v_snd_490_);
lean_dec(v___y_487_);
v___x_491_ = lean_array_push(v_a_430_, v_fst_489_);
v_fst_464_ = v___x_491_;
v_snd_465_ = v_snd_490_;
v___y_466_ = v_a_432_;
v___y_467_ = v_a_433_;
v___y_468_ = v_a_434_;
v___y_469_ = v_a_435_;
goto v___jp_463_;
}
else
{
uint8_t v_tag_492_; 
lean_dec_ref(v___x_462_);
lean_dec(v_tail_443_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_492_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_492_};
return _res;
}
}
v___jp_463_:
{
if (lean_obj_tag(v_tail_443_) == 0)
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = lean_nat_add(v_a_427_, v___x_470_);
lean_dec(v_a_427_);
v___x_472_ = lean_name_append_index_after(v___x_449_, v___x_471_);
lean_inc(v_snd_465_);
{
struct lean_results_1 _res = l_Lean_Meta_appendTagSuffix(v_snd_465_, v___x_472_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
lean_dec(v___x_472_);
if (v___y_474_ == 0)
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v_tag_478_; 
lean_dec(v___y_473_);
v___x_475_ = lean_box(0);
v___x_476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_476_, 0, v_snd_465_);
lean_ctor_set(v___x_476_, 1, v_fst_464_);
lean_ctor_set(v___x_476_, 2, v___x_475_);
v___x_477_ = lean_array_push(v___x_462_, v___x_476_);
v_tag_478_ = 0;
struct lean_results_1 _res = {v___x_477_, v_tag_478_};
return _res;
}
else
{
uint8_t v_tag_479_; 
lean_dec(v_snd_465_);
lean_dec_ref(v_fst_464_);
lean_dec_ref(v___x_462_);
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_479_};
return _res;
}
}
else
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_add(v_a_427_, v___x_480_);
lean_dec(v_a_427_);
v_a_427_ = v___x_481_;
v_a_428_ = v_snd_465_;
v_a_429_ = v_tail_443_;
v_a_430_ = v_fst_464_;
v_a_431_ = v___x_462_;
v_a_432_ = v___y_466_;
v_a_433_ = v___y_467_;
v_a_434_ = v___y_468_;
v_a_435_ = v___y_469_;
goto _start;
}
}
}
else
{
uint8_t v_tag_493_; 
lean_dec(v_snd_448_);
lean_dec(v_tail_443_);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_493_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_dec(v_snd_448_);
lean_dec(v_tail_443_);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_494_};
return _res;
}
}
else
{
uint8_t v_tag_495_; 
lean_dec(v_snd_448_);
lean_dec(v_fst_447_);
lean_dec(v_tail_443_);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_495_};
return _res;
}
}
else
{
uint8_t v_tag_496_; 
lean_dec(v_tail_443_);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v_tag_496_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_496_};
return _res;
}
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
lean_dec_ref(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_427_);
lean_dec(v_hNamePrefix_425_);
lean_dec(v_fvarId_424_);
v___x_437_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__1));
v___x_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_438_, 0, v_a_428_);
v___x_439_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___closed__5));
return l_Lean_Meta_throwTacticEx___redArg(v___x_437_, v___x_438_, v___x_439_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop___boxed(lean_object* v_fvarId_497_, lean_object* v_hNamePrefix_498_, lean_object* v_needHyps_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
uint8_t v_needHyps_boxed_510_; lean_object* v_res_511_; 
v_needHyps_boxed_510_ = lean_unbox(v_needHyps_499_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop(v_fvarId_497_, v_hNamePrefix_498_, v_needHyps_boxed_510_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
return v_res_511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseValues(lean_object* v_mvarId_512_, lean_object* v_fvarId_513_, lean_object* v_values_514_, lean_object* v_hNamePrefix_515_, uint8_t v_needHyps_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_array_to_list(v_values_514_);
v___x_524_ = ((lean_object*)(l_Lean_Meta_instInhabitedCaseValuesSubgoal_default___closed__0));
return l___private_Lean_Meta_Match_CaseValues_0__Lean_Meta_caseValues_loop(v_fvarId_513_, v_hNamePrefix_515_, v_needHyps_516_, v___x_522_, v_mvarId_512_, v___x_523_, v___x_524_, v___x_524_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_caseValues___boxed(lean_object* v_mvarId_527_, lean_object* v_fvarId_528_, lean_object* v_values_529_, lean_object* v_hNamePrefix_530_, lean_object* v_needHyps_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_){
_start:
{
uint8_t v_needHyps_boxed_537_; lean_object* v_res_538_; 
v_needHyps_boxed_537_ = lean_unbox(v_needHyps_531_);
{
struct lean_results_1 _res = l_Lean_Meta_caseValues(v_mvarId_527_, v_fvarId_528_, v_values_529_, v_hNamePrefix_530_, v_needHyps_boxed_537_, v_a_532_, v_a_533_, v_a_534_, v_a_535_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
return v_res_538_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_CaseValues(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_CaseValues(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_CaseValues(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_CaseValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_CaseValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_CaseValues(builtin);
}
#ifdef __cplusplus
}
#endif
