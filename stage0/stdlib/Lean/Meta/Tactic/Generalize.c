// Lean compiler output
// Module: Lean.Meta.Tactic.Generalize
// Imports: public import Lean.Meta.KAbstract public import Lean.Meta.Tactic.Intro public import Lean.Meta.Tactic.FVarSubst public import Lean.Meta.Tactic.Revert import Lean.Meta.AppBuilder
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
static const lean_string_object l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2;
static lean_once_cell_t l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedGeneralizeArg_default;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedGeneralizeArg;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "result is not type correct"};
static const lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "generalize"};
static const lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 87, 171, 88, 232, 182, 211, 181)}};
static const lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_generalize(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_generalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_MVarId_generalizeHyp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_generalizeHyp___closed__0 = (const lean_object*)&l_Lean_MVarId_generalizeHyp___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_generalizeHyp(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_generalizeHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_box(0);
v___x_8_ = lean_obj_once(&l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2, &l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2_once, _init_l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__2);
v___x_9_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_7_);
lean_ctor_set(v___x_9_, 2, v___x_7_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedGeneralizeArg_default(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3, &l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3_once, _init_l_Lean_Meta_instInhabitedGeneralizeArg_default___closed__3);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedGeneralizeArg(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = l_Lean_Meta_instInhabitedGeneralizeArg_default;
return v___x_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(lean_object* v_e_12_, lean_object* v___y_13_){
_start:
{
uint8_t v___x_15_; 
v___x_15_ = l_Lean_Expr_hasMVar(v_e_12_);
if (v___x_15_ == 0)
{
uint8_t v_tag_16_; 
v_tag_16_ = 0;
struct lean_results_1 _res = {v_e_12_, v_tag_16_};
return _res;
}
else
{
lean_object* v___x_17_; lean_object* v_mctx_18_; lean_object* v___x_19_; lean_object* v_fst_20_; lean_object* v_snd_21_; lean_object* v___x_22_; lean_object* v_cache_23_; lean_object* v_zetaDeltaFVarIds_24_; lean_object* v_postponed_25_; lean_object* v_diag_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_35_; 
v___x_17_ = lean_st_ref_get(v___y_13_);
v_mctx_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc_ref(v_mctx_18_);
lean_dec(v___x_17_);
v___x_19_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_12_, v_mctx_18_);
v_fst_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_fst_20_);
v_snd_21_ = lean_ctor_get(v___x_19_, 1);
lean_inc(v_snd_21_);
lean_dec_ref(v___x_19_);
v___x_22_ = lean_st_ref_take(v___y_13_);
v_cache_23_ = lean_ctor_get(v___x_22_, 1);
v_zetaDeltaFVarIds_24_ = lean_ctor_get(v___x_22_, 2);
v_postponed_25_ = lean_ctor_get(v___x_22_, 3);
v_diag_26_ = lean_ctor_get(v___x_22_, 4);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_35_ == 0)
{
lean_object* v_unused_36_; 
v_unused_36_ = lean_ctor_get(v___x_22_, 0);
lean_dec(v_unused_36_);
v___x_28_ = v___x_22_;
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_diag_26_);
lean_inc(v_postponed_25_);
lean_inc(v_zetaDeltaFVarIds_24_);
lean_inc(v_cache_23_);
lean_dec(v___x_22_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_31_; 
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 0, v_snd_21_);
v___x_31_ = v___x_28_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_snd_21_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v_cache_23_);
lean_ctor_set(v_reuseFailAlloc_34_, 2, v_zetaDeltaFVarIds_24_);
lean_ctor_set(v_reuseFailAlloc_34_, 3, v_postponed_25_);
lean_ctor_set(v_reuseFailAlloc_34_, 4, v_diag_26_);
v___x_31_ = v_reuseFailAlloc_34_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
lean_object* v___x_32_; uint8_t v_tag_33_; 
v___x_32_ = lean_st_ref_put(v___y_13_, v___x_31_);
v_tag_33_ = 0;
struct lean_results_1 _res = {v_fst_20_, v_tag_33_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg___boxed(lean_object* v_e_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_e_37_, v___y_38_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec(v___y_38_);
return v_res_40_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0(lean_object* v_e_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_e_41_, v___y_43_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___boxed(lean_object* v_e_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0(v_e_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go(lean_object* v_args_59_, uint8_t v_transparency_60_, lean_object* v_target_61_, lean_object* v_i_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_68_ = lean_array_get_size(v_args_59_);
v___x_69_ = lean_nat_dec_lt(v_i_62_, v___x_68_);
if (v___x_69_ == 0)
{
uint8_t v_tag_70_; 
v_tag_70_ = 0;
struct lean_results_1 _res = {v_target_61_, v_tag_70_};
return _res;
}
else
{
lean_object* v_arg_71_; lean_object* v_expr_72_; lean_object* v_xName_x3f_73_; lean_object* v___y_74_; uint8_t v___y_75_; 
v_arg_71_ = lean_array_fget_borrowed(v_args_59_, v_i_62_);
v_expr_72_ = lean_ctor_get(v_arg_71_, 0);
v_xName_x3f_73_ = lean_ctor_get(v_arg_71_, 1);
lean_inc_ref(v_expr_72_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_expr_72_, v_a_64_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
if (v___y_75_ == 0)
{
lean_object* v___x_76_; 
lean_inc(v___y_74_);
v___x_76_ = lean_infer_type(v___y_74_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
if (lean_ptr_tag(v___x_76_) == 0)
{
lean_object* v_a_77_; lean_object* v___y_78_; uint8_t v___y_79_; 
v_a_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_77_);
lean_dec_ref_known(v___x_76_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_a_77_, v_a_64_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
if (v___y_79_ == 0)
{
lean_object* v___y_81_; lean_object* v___y_82_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___y_91_; uint8_t v___y_92_; 
v___x_89_ = lean_unsigned_to_nat(1u);
v___x_90_ = lean_nat_add(v_i_62_, v___x_89_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go(v_args_59_, v_transparency_60_, v_target_61_, v___x_90_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
v___y_91_ = _res.v0;
v___y_92_ = _res.v1;
}
lean_dec(v___x_90_);
if (v___y_92_ == 0)
{
lean_object* v_xName_94_; lean_object* v___y_95_; lean_object* v___y_96_; lean_object* v___y_97_; lean_object* v___y_98_; 
if (lean_obj_tag(v_xName_x3f_73_) == 1)
{
lean_object* v_val_118_; 
v_val_118_ = lean_ctor_get(v_xName_x3f_73_, 0);
lean_inc(v_val_118_);
v_xName_94_ = v_val_118_;
v___y_95_ = v_a_63_;
v___y_96_ = v_a_64_;
v___y_97_ = v_a_65_;
v___y_98_ = v_a_66_;
goto v___jp_93_;
}
else
{
lean_object* v___x_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v___x_119_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_119_, v_a_65_, v_a_66_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
if (v___y_121_ == 0)
{
v_xName_94_ = v___y_120_;
v___y_95_ = v_a_63_;
v___y_96_ = v_a_64_;
v___y_97_ = v_a_65_;
v___y_98_ = v_a_66_;
goto v___jp_93_;
}
else
{
uint8_t v_tag_122_; 
lean_dec(v___y_91_);
lean_dec(v___y_78_);
lean_dec(v___y_74_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_120_, v_tag_122_};
return _res;
}
}
v___jp_93_:
{
lean_object* v___x_99_; uint8_t v_transparency_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_99_ = l_Lean_Meta_Context_config(v___y_95_);
v_transparency_100_ = lean_ctor_get_uint8(v___x_99_, 9);
lean_dec_ref(v___x_99_);
v___x_101_ = lean_box(0);
v___x_102_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_100_, v_transparency_60_);
if (v___x_102_ == 0)
{
lean_object* v_keyedConfig_103_; uint8_t v_trackZetaDelta_104_; lean_object* v_zetaDeltaSet_105_; lean_object* v_lctx_106_; lean_object* v_localInstances_107_; lean_object* v_defEqCtx_x3f_108_; lean_object* v_synthPendingDepth_109_; lean_object* v_customCanUnfoldPredicate_x3f_110_; uint8_t v_univApprox_111_; uint8_t v_inTypeClassResolution_112_; uint8_t v_cacheInferType_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v_keyedConfig_103_ = lean_ctor_get(v___y_95_, 0);
v_trackZetaDelta_104_ = lean_ctor_get_uint8(v___y_95_, sizeof(void*)*7);
v_zetaDeltaSet_105_ = lean_ctor_get(v___y_95_, 1);
v_lctx_106_ = lean_ctor_get(v___y_95_, 2);
v_localInstances_107_ = lean_ctor_get(v___y_95_, 3);
v_defEqCtx_x3f_108_ = lean_ctor_get(v___y_95_, 4);
v_synthPendingDepth_109_ = lean_ctor_get(v___y_95_, 5);
v_customCanUnfoldPredicate_x3f_110_ = lean_ctor_get(v___y_95_, 6);
v_univApprox_111_ = lean_ctor_get_uint8(v___y_95_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_112_ = lean_ctor_get_uint8(v___y_95_, sizeof(void*)*7 + 2);
v_cacheInferType_113_ = lean_ctor_get_uint8(v___y_95_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_103_);
v___x_114_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_60_, v_keyedConfig_103_);
lean_inc(v_customCanUnfoldPredicate_x3f_110_);
lean_inc(v_synthPendingDepth_109_);
lean_inc(v_defEqCtx_x3f_108_);
lean_inc_ref(v_localInstances_107_);
lean_inc_ref(v_lctx_106_);
lean_inc(v_zetaDeltaSet_105_);
v___x_115_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v_zetaDeltaSet_105_);
lean_ctor_set(v___x_115_, 2, v_lctx_106_);
lean_ctor_set(v___x_115_, 3, v_localInstances_107_);
lean_ctor_set(v___x_115_, 4, v_defEqCtx_x3f_108_);
lean_ctor_set(v___x_115_, 5, v_synthPendingDepth_109_);
lean_ctor_set(v___x_115_, 6, v_customCanUnfoldPredicate_x3f_110_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*7, v_trackZetaDelta_104_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*7 + 1, v_univApprox_111_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*7 + 2, v_inTypeClassResolution_112_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*7 + 3, v_cacheInferType_113_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v___y_91_, v___y_74_, v___x_101_, v___x_115_, v___y_96_, v___y_97_, v___y_98_);
v___x_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_116_, 0, _res.v0);
}
lean_dec_ref_known(v___x_115_, 7);
v___y_81_ = v_xName_94_;
v___y_82_ = v___x_116_;
goto v___jp_80_;
}
else
{
lean_object* v___x_117_; 
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v___y_91_, v___y_74_, v___x_101_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___x_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_117_, 0, _res.v0);
}
v___y_81_ = v_xName_94_;
v___y_82_ = v___x_117_;
goto v___jp_80_;
}
}
}
else
{
lean_dec(v___y_78_);
lean_dec(v___y_74_);
struct lean_results_1 _res = {v___y_91_, v___y_92_};
return _res;
}
v___jp_80_:
{
if (lean_ptr_tag(v___y_82_) == 0)
{
lean_object* v_a_83_; uint8_t v___x_84_; lean_object* v___x_85_; uint8_t v_tag_86_; 
v_a_83_ = lean_ctor_get(v___y_82_, 0);
lean_inc(v_a_83_);
lean_dec_ref_known(v___y_82_, 1);
v___x_84_ = 0;
v___x_85_ = l_Lean_mkForall(v___y_81_, v___x_84_, v___y_78_, v_a_83_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
else
{
lean_object* v_a_87_; uint8_t v_tag_88_; 
lean_dec(v___y_81_);
lean_dec(v___y_78_);
v_a_87_ = lean_ctor_get(v___y_82_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___y_82_, 1);
v_tag_88_ = 1;
struct lean_results_1 _res = {v_a_87_, v_tag_88_};
return _res;
}
}
}
else
{
lean_dec(v___y_74_);
lean_dec_ref(v_target_61_);
struct lean_results_1 _res = {v___y_78_, v___y_79_};
return _res;
}
}
else
{
lean_dec(v___y_74_);
lean_dec_ref(v_target_61_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_76_);
lean_dec_ref(v___x_76_);
return _res;
}
}
else
{
lean_dec_ref(v_target_61_);
struct lean_results_1 _res = {v___y_74_, v___y_75_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go___boxed(lean_object* v_args_123_, lean_object* v_transparency_124_, lean_object* v_target_125_, lean_object* v_i_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
uint8_t v_transparency_boxed_132_; lean_object* v_res_133_; 
v_transparency_boxed_132_ = lean_unbox(v_transparency_124_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go(v_args_123_, v_transparency_boxed_132_, v_target_125_, v_i_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_i_126_);
lean_dec_ref(v_args_123_);
return v_res_133_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27(lean_object* v_args_134_, lean_object* v_xs_135_, lean_object* v_type_136_, lean_object* v_i_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = lean_array_get_size(v_xs_135_);
v___x_144_ = lean_nat_dec_lt(v_i_137_, v___x_143_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v_tag_147_; 
lean_dec(v_i_137_);
v___x_145_ = lean_box(0);
v___x_146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
lean_ctor_set(v___x_146_, 1, v_type_136_);
v_tag_147_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
else
{
lean_object* v___x_148_; lean_object* v_arg_149_; lean_object* v_hName_x3f_150_; 
v___x_148_ = l_Lean_Meta_instInhabitedGeneralizeArg_default;
v_arg_149_ = lean_array_get_borrowed(v___x_148_, v_args_134_, v_i_137_);
v_hName_x3f_150_ = lean_ctor_get(v_arg_149_, 2);
if (lean_obj_tag(v_hName_x3f_150_) == 1)
{
lean_object* v_expr_151_; lean_object* v_val_152_; lean_object* v_fst_154_; lean_object* v_snd_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___y_159_; lean_object* v___x_177_; lean_object* v___x_178_; 
v_expr_151_ = lean_ctor_get(v_arg_149_, 0);
v_val_152_ = lean_ctor_get(v_hName_x3f_150_, 0);
v___x_177_ = lean_array_fget_borrowed(v_xs_135_, v_i_137_);
lean_inc(v___x_177_);
v___x_178_ = lean_infer_type(v___x_177_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; lean_object* v___y_180_; uint8_t v___y_181_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_178_, 1);
lean_inc_ref(v_expr_151_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_expr_151_, v_a_139_);
v___y_180_ = _res.v0;
v___y_181_ = _res.v1;
}
if (v___y_181_ == 0)
{
lean_object* v___x_182_; 
lean_inc(v___y_180_);
v___x_182_ = lean_infer_type(v___y_180_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
if (lean_ptr_tag(v___x_182_) == 0)
{
lean_object* v_a_183_; lean_object* v___y_184_; uint8_t v___y_185_; 
v_a_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_a_183_);
lean_dec_ref_known(v___x_182_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_a_183_, v_a_139_);
v___y_184_ = _res.v0;
v___y_185_ = _res.v1;
}
if (v___y_185_ == 0)
{
lean_object* v___y_186_; uint8_t v___y_187_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_179_, v___y_184_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
uint8_t v___x_188_; 
v___x_188_ = lean_unbox(v___y_186_);
lean_dec(v___y_186_);
if (v___x_188_ == 0)
{
lean_object* v___y_189_; uint8_t v___y_190_; 
lean_inc(v___x_177_);
lean_inc(v___y_180_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v___y_180_, v___x_177_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
if (v___y_190_ == 0)
{
lean_object* v___y_191_; uint8_t v___y_192_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v___y_180_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
v_fst_154_ = v___y_189_;
v_snd_155_ = v___y_191_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
v___y_159_ = v_a_141_;
goto v___jp_153_;
}
else
{
uint8_t v_tag_193_; 
lean_dec(v___y_189_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_191_, v_tag_193_};
return _res;
}
}
else
{
uint8_t v_tag_194_; 
lean_dec(v___y_180_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_194_ = 1;
struct lean_results_1 _res = {v___y_189_, v_tag_194_};
return _res;
}
}
else
{
lean_object* v___y_195_; uint8_t v___y_196_; 
lean_inc(v___x_177_);
lean_inc(v___y_180_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_180_, v___x_177_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
lean_object* v___y_197_; uint8_t v___y_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_180_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_197_ = _res.v0;
v___y_198_ = _res.v1;
}
if (v___y_198_ == 0)
{
v_fst_154_ = v___y_195_;
v_snd_155_ = v___y_197_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
v___y_159_ = v_a_141_;
goto v___jp_153_;
}
else
{
uint8_t v_tag_199_; 
lean_dec(v___y_195_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_197_, v_tag_199_};
return _res;
}
}
else
{
uint8_t v_tag_200_; 
lean_dec(v___y_180_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_195_, v_tag_200_};
return _res;
}
}
}
else
{
uint8_t v_tag_201_; 
lean_dec(v___y_180_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_186_, v_tag_201_};
return _res;
}
}
else
{
uint8_t v_tag_202_; 
lean_dec(v___y_180_);
lean_dec(v_a_179_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_202_ = 1;
struct lean_results_1 _res = {v___y_184_, v_tag_202_};
return _res;
}
}
else
{
lean_object* v_a_203_; uint8_t v_tag_204_; 
lean_dec(v___y_180_);
lean_dec(v_a_179_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_a_203_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_182_, 1);
v_tag_204_ = 1;
struct lean_results_1 _res = {v_a_203_, v_tag_204_};
return _res;
}
}
else
{
uint8_t v_tag_205_; 
lean_dec(v_a_179_);
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_tag_205_ = 1;
struct lean_results_1 _res = {v___y_180_, v_tag_205_};
return _res;
}
}
else
{
lean_object* v_a_206_; uint8_t v_tag_207_; 
lean_dec(v_i_137_);
lean_dec_ref(v_type_136_);
v_a_206_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_178_, 1);
v_tag_207_ = 1;
struct lean_results_1 _res = {v_a_206_, v_tag_207_};
return _res;
}
v___jp_153_:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___y_162_; uint8_t v___y_163_; 
v___x_160_ = lean_unsigned_to_nat(1u);
v___x_161_ = lean_nat_add(v_i_137_, v___x_160_);
lean_dec(v_i_137_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27(v_args_134_, v_xs_135_, v_type_136_, v___x_161_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
if (v___y_163_ == 0)
{
lean_object* v_fst_164_; lean_object* v_snd_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_176_; 
v_fst_164_ = lean_ctor_get(v___y_162_, 0);
v_snd_165_ = lean_ctor_get(v___y_162_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v___y_162_);
if (v_isSharedCheck_176_ == 0)
{
v___x_167_ = v___y_162_;
v_isShared_168_ = v_isSharedCheck_176_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_snd_165_);
lean_inc(v_fst_164_);
lean_dec(v___y_162_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_176_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_169_, 0, v_snd_155_);
lean_ctor_set(v___x_169_, 1, v_fst_164_);
v___x_170_ = 0;
lean_inc(v_val_152_);
v___x_171_ = l_Lean_mkForall(v_val_152_, v___x_170_, v_fst_154_, v_snd_165_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v___x_171_);
lean_ctor_set(v___x_167_, 0, v___x_169_);
v___x_173_ = v___x_167_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v___x_171_);
v___x_173_ = v_reuseFailAlloc_175_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
uint8_t v_tag_174_; 
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
}
}
else
{
lean_dec_ref(v_snd_155_);
lean_dec_ref(v_fst_154_);
struct lean_results_1 _res = {v___y_162_, v___y_163_};
return _res;
}
}
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = lean_unsigned_to_nat(1u);
v___x_209_ = lean_nat_add(v_i_137_, v___x_208_);
lean_dec(v_i_137_);
v_i_137_ = v___x_209_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27___boxed(lean_object* v_args_212_, lean_object* v_xs_213_, lean_object* v_type_214_, lean_object* v_i_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27(v_args_212_, v_xs_213_, v_type_214_, v_i_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_xs_213_);
lean_dec_ref(v_args_212_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0(lean_object* v_k_222_, lean_object* v_b_223_, lean_object* v_c_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
lean_object* v___x_230_; 
lean_inc(v___y_228_);
lean_inc_ref(v___y_227_);
lean_inc(v___y_226_);
lean_inc_ref(v___y_225_);
v___x_230_ = lean_apply_7(v_k_222_, v_b_223_, v_c_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_230_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_230_);
lean_dec_ref(v___x_230_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0___boxed(lean_object* v_k_231_, lean_object* v_b_232_, lean_object* v_c_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0(v_k_231_, v_b_232_, v_c_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg(lean_object* v_type_240_, lean_object* v_maxFVars_x3f_241_, lean_object* v_k_242_, uint8_t v_cleanupAnnotations_243_, uint8_t v_whnfType_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
lean_object* v___f_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v___f_250_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_250_, 0, v_k_242_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_240_, v_maxFVars_x3f_241_, v___f_250_, v_cleanupAnnotations_243_, v_whnfType_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
uint8_t v_tag_253_; 
v_tag_253_ = 0;
struct lean_results_1 _res = {v___y_251_, v_tag_253_};
return _res;
}
else
{
uint8_t v_tag_254_; 
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_254_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg___boxed(lean_object* v_type_255_, lean_object* v_maxFVars_x3f_256_, lean_object* v_k_257_, lean_object* v_cleanupAnnotations_258_, lean_object* v_whnfType_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_265_; uint8_t v_whnfType_boxed_266_; lean_object* v_res_267_; 
v_cleanupAnnotations_boxed_265_ = lean_unbox(v_cleanupAnnotations_258_);
v_whnfType_boxed_266_ = lean_unbox(v_whnfType_259_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg(v_type_255_, v_maxFVars_x3f_256_, v_k_257_, v_cleanupAnnotations_boxed_265_, v_whnfType_boxed_266_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3(lean_object* v_00_u03b1_268_, lean_object* v_type_269_, lean_object* v_maxFVars_x3f_270_, lean_object* v_k_271_, uint8_t v_cleanupAnnotations_272_, uint8_t v_whnfType_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg(v_type_269_, v_maxFVars_x3f_270_, v_k_271_, v_cleanupAnnotations_272_, v_whnfType_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___boxed(lean_object* v_00_u03b1_281_, lean_object* v_type_282_, lean_object* v_maxFVars_x3f_283_, lean_object* v_k_284_, lean_object* v_cleanupAnnotations_285_, lean_object* v_whnfType_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_292_; uint8_t v_whnfType_boxed_293_; lean_object* v_res_294_; 
v_cleanupAnnotations_boxed_292_ = lean_unbox(v_cleanupAnnotations_285_);
v_whnfType_boxed_293_ = lean_unbox(v_whnfType_286_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3(v_00_u03b1_281_, v_type_282_, v_maxFVars_x3f_283_, v_k_284_, v_cleanupAnnotations_boxed_292_, v_whnfType_boxed_293_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg(lean_object* v_mvarId_295_, lean_object* v_x_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___y_302_; uint8_t v___y_303_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_295_, v_x_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
uint8_t v_tag_304_; 
v_tag_304_ = 0;
struct lean_results_1 _res = {v___y_302_, v_tag_304_};
return _res;
}
else
{
uint8_t v_tag_305_; 
v_tag_305_ = 1;
struct lean_results_1 _res = {v___y_302_, v_tag_305_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg___boxed(lean_object* v_mvarId_306_, lean_object* v_x_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v_res_313_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg(v_mvarId_306_, v_x_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
return v_res_313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4(lean_object* v_00_u03b1_314_, lean_object* v_mvarId_315_, lean_object* v_x_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg(v_mvarId_315_, v_x_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___boxed(lean_object* v_00_u03b1_324_, lean_object* v_mvarId_325_, lean_object* v_x_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
lean_object* v_res_332_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4(v_00_u03b1_324_, v_mvarId_325_, v_x_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v_res_332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_332_, 0, _res.v0);
}
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
return v_res_332_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0(lean_object* v_args_333_, lean_object* v___x_334_, uint8_t v___x_335_, uint8_t v___x_336_, lean_object* v_xs_337_, lean_object* v_type_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v___y_344_; uint8_t v___y_345_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_x27(v_args_333_, v_xs_337_, v_type_338_, v___x_334_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_344_ = _res.v0;
v___y_345_ = _res.v1;
}
if (v___y_345_ == 0)
{
lean_object* v_fst_346_; lean_object* v_snd_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_359_; 
v_fst_346_ = lean_ctor_get(v___y_344_, 0);
v_snd_347_ = lean_ctor_get(v___y_344_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v___y_344_);
if (v_isSharedCheck_359_ == 0)
{
v___x_349_ = v___y_344_;
v_isShared_350_ = v_isSharedCheck_359_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_snd_347_);
lean_inc(v_fst_346_);
lean_dec(v___y_344_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_359_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
uint8_t v___x_351_; lean_object* v___y_352_; uint8_t v___y_353_; 
v___x_351_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_337_, v_snd_347_, v___x_335_, v___x_336_, v___x_336_, v___x_351_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
lean_object* v___x_355_; 
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 1, v___y_352_);
v___x_355_ = v___x_349_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_fst_346_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v___y_352_);
v___x_355_ = v_reuseFailAlloc_357_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
uint8_t v_tag_356_; 
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
else
{
uint8_t v_tag_358_; 
lean_del_object(v___x_349_);
lean_dec(v_fst_346_);
v_tag_358_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_358_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_344_, v___y_345_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0___boxed(lean_object* v_args_360_, lean_object* v___x_361_, lean_object* v___x_362_, lean_object* v___x_363_, lean_object* v_xs_364_, lean_object* v_type_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
uint8_t v___x_3931__boxed_371_; uint8_t v___x_3932__boxed_372_; lean_object* v_res_373_; 
v___x_3931__boxed_371_ = lean_unbox(v___x_362_);
v___x_3932__boxed_372_ = lean_unbox(v___x_363_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0(v_args_360_, v___x_361_, v___x_3931__boxed_371_, v___x_3932__boxed_372_, v_xs_364_, v_type_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v_res_373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_373_, 0, _res.v0);
}
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec_ref(v_xs_364_);
lean_dec_ref(v_args_360_);
return v_res_373_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2(lean_object* v_as_374_, size_t v_i_375_, size_t v_stop_376_){
_start:
{
uint8_t v___x_377_; 
v___x_377_ = lean_usize_dec_eq(v_i_375_, v_stop_376_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; lean_object* v_hName_x3f_379_; 
v___x_378_ = lean_array_uget_borrowed(v_as_374_, v_i_375_);
v_hName_x3f_379_ = lean_ctor_get(v___x_378_, 2);
if (!lean_is_scalar(v_hName_x3f_379_))
{
uint8_t v___x_383_; 
v___x_383_ = 1;
return v___x_383_;
}
else
{
size_t v___x_380_; size_t v___x_381_; 
v___x_380_ = ((size_t)1ULL);
v___x_381_ = lean_usize_add(v_i_375_, v___x_380_);
v_i_375_ = v___x_381_;
goto _start;
}
}
else
{
uint8_t v___x_384_; 
v___x_384_ = 0;
return v___x_384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2___boxed(lean_object* v_as_385_, lean_object* v_i_386_, lean_object* v_stop_387_){
_start:
{
size_t v_i_boxed_388_; size_t v_stop_boxed_389_; uint8_t v_res_390_; lean_object* v_r_391_; 
v_i_boxed_388_ = lean_unbox_usize(v_i_386_);
lean_dec(v_i_386_);
v_stop_boxed_389_ = lean_unbox_usize(v_stop_387_);
lean_dec(v_stop_387_);
v_res_390_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2(v_as_385_, v_i_boxed_388_, v_stop_boxed_389_);
lean_dec_ref(v_as_385_);
v_r_391_ = lean_box(v_res_390_);
return v_r_391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0(size_t v_sz_392_, size_t v_i_393_, lean_object* v_bs_394_){
_start:
{
uint8_t v___x_395_; 
v___x_395_ = lean_usize_dec_lt(v_i_393_, v_sz_392_);
if (v___x_395_ == 0)
{
return v_bs_394_;
}
else
{
lean_object* v_v_396_; lean_object* v_expr_397_; lean_object* v___x_398_; lean_object* v_bs_x27_399_; size_t v___x_400_; size_t v___x_401_; lean_object* v___x_402_; 
v_v_396_ = lean_array_uget_borrowed(v_bs_394_, v_i_393_);
v_expr_397_ = lean_ctor_get(v_v_396_, 0);
lean_inc_ref(v_expr_397_);
v___x_398_ = lean_unsigned_to_nat(0u);
v_bs_x27_399_ = lean_array_uset(v_bs_394_, v_i_393_, v___x_398_);
v___x_400_ = ((size_t)1ULL);
v___x_401_ = lean_usize_add(v_i_393_, v___x_400_);
v___x_402_ = lean_array_uset(v_bs_x27_399_, v_i_393_, v_expr_397_);
v_i_393_ = v___x_401_;
v_bs_394_ = v___x_402_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0___boxed(lean_object* v_sz_404_, lean_object* v_i_405_, lean_object* v_bs_406_){
_start:
{
size_t v_sz_boxed_407_; size_t v_i_boxed_408_; lean_object* v_res_409_; 
v_sz_boxed_407_ = lean_unbox_usize(v_sz_404_);
lean_dec(v_sz_404_);
v_i_boxed_408_ = lean_unbox_usize(v_i_405_);
lean_dec(v_i_405_);
v_res_409_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0(v_sz_boxed_407_, v_i_boxed_408_, v_bs_406_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7___redArg(lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
lean_object* v_ks_414_; lean_object* v_vs_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_439_; 
v_ks_414_ = lean_ctor_get(v_x_410_, 0);
v_vs_415_ = lean_ctor_get(v_x_410_, 1);
v_isSharedCheck_439_ = !lean_is_exclusive(v_x_410_);
if (v_isSharedCheck_439_ == 0)
{
v___x_417_ = v_x_410_;
v_isShared_418_ = v_isSharedCheck_439_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_vs_415_);
lean_inc(v_ks_414_);
lean_dec(v_x_410_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_439_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_419_ = lean_array_get_size(v_ks_414_);
v___x_420_ = lean_nat_dec_lt(v_x_411_, v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
lean_dec(v_x_411_);
v___x_421_ = lean_array_push(v_ks_414_, v_x_412_);
v___x_422_ = lean_array_push(v_vs_415_, v_x_413_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___x_422_);
lean_ctor_set(v___x_417_, 0, v___x_421_);
v___x_424_ = v___x_417_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v___x_422_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
else
{
lean_object* v_k_x27_426_; uint8_t v___x_427_; 
v_k_x27_426_ = lean_array_fget_borrowed(v_ks_414_, v_x_411_);
v___x_427_ = l_Lean_instBEqMVarId_beq(v_x_412_, v_k_x27_426_);
if (v___x_427_ == 0)
{
lean_object* v___x_429_; 
if (v_isShared_418_ == 0)
{
v___x_429_ = v___x_417_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_ks_414_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_vs_415_);
v___x_429_ = v_reuseFailAlloc_433_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = lean_unsigned_to_nat(1u);
v___x_431_ = lean_nat_add(v_x_411_, v___x_430_);
lean_dec(v_x_411_);
v_x_410_ = v___x_429_;
v_x_411_ = v___x_431_;
goto _start;
}
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_437_; 
v___x_434_ = lean_array_fset(v_ks_414_, v_x_411_, v_x_412_);
v___x_435_ = lean_array_fset(v_vs_415_, v_x_411_, v_x_413_);
lean_dec(v_x_411_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___x_435_);
lean_ctor_set(v___x_417_, 0, v___x_434_);
v___x_437_ = v___x_417_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v___x_435_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6___redArg(lean_object* v_n_440_, lean_object* v_k_441_, lean_object* v_v_442_){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7___redArg(v_n_440_, v___x_443_, v_k_441_, v_v_442_);
return v___x_444_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(lean_object* v_x_446_, size_t v_x_447_, size_t v_x_448_, lean_object* v_x_449_, lean_object* v_x_450_){
_start:
{
if (lean_ptr_tag(v_x_446_) == 0)
{
lean_object* v_es_451_; size_t v___x_452_; size_t v___x_453_; lean_object* v_j_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v_es_451_ = lean_ctor_get(v_x_446_, 0);
v___x_452_ = ((size_t)31ULL);
v___x_453_ = lean_usize_land(v_x_447_, v___x_452_);
v_j_454_ = lean_usize_to_nat(v___x_453_);
v___x_455_ = lean_array_get_size(v_es_451_);
v___x_456_ = lean_nat_dec_lt(v_j_454_, v___x_455_);
if (v___x_456_ == 0)
{
lean_dec(v_j_454_);
lean_dec(v_x_450_);
lean_dec(v_x_449_);
return v_x_446_;
}
else
{
lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_496_; 
lean_inc_ref(v_es_451_);
v_isSharedCheck_496_ = !lean_is_exclusive(v_x_446_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; 
v_unused_497_ = lean_ctor_get(v_x_446_, 0);
lean_dec(v_unused_497_);
v___x_458_ = v_x_446_;
v_isShared_459_ = v_isSharedCheck_496_;
goto v_resetjp_457_;
}
else
{
lean_dec(v_x_446_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_496_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v_xs_460_; lean_object* v_v_461_; lean_object* v___x_462_; lean_object* v_xs_x27_463_; lean_object* v___y_465_; 
v_xs_460_ = lean_ensure_exclusive_array(v_es_451_);
v_v_461_ = lean_array_fget_borrowed(v_xs_460_, v_j_454_);
v___x_462_ = lean_box(0);
v_xs_x27_463_ = lean_array_fset_exclusive_no_dec(v_xs_460_, v_j_454_, v___x_462_);
switch(lean_obj_tag(v_v_461_))
{
case 0:
{
lean_object* v_key_470_; lean_object* v_val_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_481_; 
v_key_470_ = lean_ctor_get(v_v_461_, 0);
v_val_471_ = lean_ctor_get(v_v_461_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v_v_461_);
if (v_isSharedCheck_481_ == 0)
{
v___x_473_ = v_v_461_;
v_isShared_474_ = v_isSharedCheck_481_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_val_471_);
lean_inc(v_key_470_);
lean_dec(v_v_461_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_481_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
uint8_t v___x_475_; 
v___x_475_ = l_Lean_instBEqMVarId_beq(v_x_449_, v_key_470_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
lean_del_object(v___x_473_);
v___x_476_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_470_, v_val_471_, v_x_449_, v_x_450_);
v___x_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
v___y_465_ = v___x_477_;
goto v___jp_464_;
}
else
{
lean_object* v___x_479_; 
lean_dec(v_val_471_);
lean_dec(v_key_470_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v_x_450_);
lean_ctor_set(v___x_473_, 0, v_x_449_);
v___x_479_ = v___x_473_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_x_449_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_x_450_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
v___y_465_ = v___x_479_;
goto v___jp_464_;
}
}
}
}
case 1:
{
lean_object* v_node_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_494_; 
v_node_482_ = lean_ctor_get(v_v_461_, 0);
v_isSharedCheck_494_ = !lean_is_exclusive(v_v_461_);
if (v_isSharedCheck_494_ == 0)
{
v___x_484_ = v_v_461_;
v_isShared_485_ = v_isSharedCheck_494_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_node_482_);
lean_dec(v_v_461_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_494_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
size_t v___x_486_; size_t v___x_487_; size_t v___x_488_; size_t v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_486_ = ((size_t)5ULL);
v___x_487_ = lean_usize_shift_right(v_x_447_, v___x_486_);
v___x_488_ = ((size_t)1ULL);
v___x_489_ = lean_usize_add(v_x_448_, v___x_488_);
v___x_490_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(v_node_482_, v___x_487_, v___x_489_, v_x_449_, v_x_450_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 0, v___x_490_);
v___x_492_ = v___x_484_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_490_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
v___y_465_ = v___x_492_;
goto v___jp_464_;
}
}
}
case 2:
{
lean_object* v___x_495_; 
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v_x_449_);
lean_ctor_set(v___x_495_, 1, v_x_450_);
v___y_465_ = v___x_495_;
goto v___jp_464_;
}
default: LEAN_UNREACHABLE();
}
v___jp_464_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = lean_array_fset(v_xs_x27_463_, v_j_454_, v___y_465_);
lean_dec(v_j_454_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v___x_466_);
v___x_468_ = v___x_458_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
}
else
{
lean_object* v_ks_498_; lean_object* v_vs_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_517_; 
v_ks_498_ = lean_ctor_get(v_x_446_, 0);
v_vs_499_ = lean_ctor_get(v_x_446_, 1);
v_isSharedCheck_517_ = !lean_is_exclusive(v_x_446_);
if (v_isSharedCheck_517_ == 0)
{
v___x_501_ = v_x_446_;
v_isShared_502_ = v_isSharedCheck_517_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_vs_499_);
lean_inc(v_ks_498_);
lean_dec(v_x_446_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_517_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_504_; 
if (v_isShared_502_ == 0)
{
v___x_504_ = v___x_501_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_ks_498_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_vs_499_);
v___x_504_ = v_reuseFailAlloc_516_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
lean_object* v_newNode_505_; size_t v___x_506_; uint8_t v___x_507_; 
v_newNode_505_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6___redArg(v___x_504_, v_x_449_, v_x_450_);
v___x_506_ = ((size_t)7ULL);
v___x_507_ = lean_usize_dec_le(v___x_506_, v_x_448_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_508_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_505_);
v___x_509_ = lean_unsigned_to_nat(4u);
v___x_510_ = lean_nat_dec_lt(v___x_508_, v___x_509_);
lean_dec(v___x_508_);
if (v___x_510_ == 0)
{
lean_object* v_ks_511_; lean_object* v_vs_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v_ks_511_ = lean_ctor_get(v_newNode_505_, 0);
lean_inc_ref(v_ks_511_);
v_vs_512_ = lean_ctor_get(v_newNode_505_, 1);
lean_inc_ref(v_vs_512_);
lean_dec_ref(v_newNode_505_);
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___closed__0);
v___x_515_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg(v_x_448_, v_ks_511_, v_vs_512_, v___x_513_, v___x_514_);
lean_dec_ref(v_vs_512_);
lean_dec_ref(v_ks_511_);
return v___x_515_;
}
else
{
return v_newNode_505_;
}
}
else
{
return v_newNode_505_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg(size_t v_depth_518_, lean_object* v_keys_519_, lean_object* v_vals_520_, lean_object* v_i_521_, lean_object* v_entries_522_){
_start:
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_array_get_size(v_keys_519_);
v___x_524_ = lean_nat_dec_lt(v_i_521_, v___x_523_);
if (v___x_524_ == 0)
{
lean_dec(v_i_521_);
return v_entries_522_;
}
else
{
lean_object* v_k_525_; lean_object* v_v_526_; uint64_t v___x_527_; size_t v_h_528_; size_t v___x_529_; lean_object* v___x_530_; size_t v___x_531_; size_t v___x_532_; size_t v___x_533_; size_t v_h_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v_k_525_ = lean_array_fget_borrowed(v_keys_519_, v_i_521_);
v_v_526_ = lean_array_fget_borrowed(v_vals_520_, v_i_521_);
v___x_527_ = l_Lean_instHashableMVarId_hash(v_k_525_);
v_h_528_ = lean_uint64_to_usize(v___x_527_);
v___x_529_ = ((size_t)5ULL);
v___x_530_ = lean_unsigned_to_nat(1u);
v___x_531_ = ((size_t)1ULL);
v___x_532_ = lean_usize_sub(v_depth_518_, v___x_531_);
v___x_533_ = lean_usize_mul(v___x_529_, v___x_532_);
v_h_534_ = lean_usize_shift_right(v_h_528_, v___x_533_);
v___x_535_ = lean_nat_add(v_i_521_, v___x_530_);
lean_dec(v_i_521_);
lean_inc(v_v_526_);
lean_inc(v_k_525_);
v___x_536_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(v_entries_522_, v_h_534_, v_depth_518_, v_k_525_, v_v_526_);
v_i_521_ = v___x_535_;
v_entries_522_ = v___x_536_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg___boxed(lean_object* v_depth_538_, lean_object* v_keys_539_, lean_object* v_vals_540_, lean_object* v_i_541_, lean_object* v_entries_542_){
_start:
{
size_t v_depth_boxed_543_; lean_object* v_res_544_; 
v_depth_boxed_543_ = lean_unbox_usize(v_depth_538_);
lean_dec(v_depth_538_);
v_res_544_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg(v_depth_boxed_543_, v_keys_539_, v_vals_540_, v_i_541_, v_entries_542_);
lean_dec_ref(v_vals_540_);
lean_dec_ref(v_keys_539_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_x_545_, lean_object* v_x_546_, lean_object* v_x_547_, lean_object* v_x_548_, lean_object* v_x_549_){
_start:
{
size_t v_x_4090__boxed_550_; size_t v_x_4091__boxed_551_; lean_object* v_res_552_; 
v_x_4090__boxed_550_ = lean_unbox_usize(v_x_546_);
lean_dec(v_x_546_);
v_x_4091__boxed_551_ = lean_unbox_usize(v_x_547_);
lean_dec(v_x_547_);
v_res_552_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(v_x_545_, v_x_4090__boxed_550_, v_x_4091__boxed_551_, v_x_548_, v_x_549_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1___redArg(lean_object* v_x_553_, lean_object* v_x_554_, lean_object* v_x_555_){
_start:
{
uint64_t v___x_556_; size_t v___x_557_; size_t v___x_558_; lean_object* v___x_559_; 
v___x_556_ = l_Lean_instHashableMVarId_hash(v_x_554_);
v___x_557_ = lean_uint64_to_usize(v___x_556_);
v___x_558_ = ((size_t)1ULL);
v___x_559_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(v_x_553_, v___x_557_, v___x_558_, v_x_554_, v_x_555_);
return v___x_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(lean_object* v_mvarId_560_, lean_object* v_val_561_, lean_object* v___y_562_){
_start:
{
lean_object* v___x_564_; lean_object* v_mctx_565_; lean_object* v_cache_566_; lean_object* v_zetaDeltaFVarIds_567_; lean_object* v_postponed_568_; lean_object* v_diag_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_598_; 
v___x_564_ = lean_st_ref_take(v___y_562_);
v_mctx_565_ = lean_ctor_get(v___x_564_, 0);
v_cache_566_ = lean_ctor_get(v___x_564_, 1);
v_zetaDeltaFVarIds_567_ = lean_ctor_get(v___x_564_, 2);
v_postponed_568_ = lean_ctor_get(v___x_564_, 3);
v_diag_569_ = lean_ctor_get(v___x_564_, 4);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_564_);
if (v_isSharedCheck_598_ == 0)
{
v___x_571_ = v___x_564_;
v_isShared_572_ = v_isSharedCheck_598_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_diag_569_);
lean_inc(v_postponed_568_);
lean_inc(v_zetaDeltaFVarIds_567_);
lean_inc(v_cache_566_);
lean_inc(v_mctx_565_);
lean_dec(v___x_564_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_598_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v_depth_573_; lean_object* v_levelAssignDepth_574_; lean_object* v_lmvarCounter_575_; lean_object* v_mvarCounter_576_; lean_object* v_lDecls_577_; lean_object* v_decls_578_; lean_object* v_userNames_579_; lean_object* v_lAssignment_580_; lean_object* v_eAssignment_581_; lean_object* v_dAssignment_582_; lean_object* v_instanceTypedMVars_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_597_; 
v_depth_573_ = lean_ctor_get(v_mctx_565_, 0);
v_levelAssignDepth_574_ = lean_ctor_get(v_mctx_565_, 1);
v_lmvarCounter_575_ = lean_ctor_get(v_mctx_565_, 2);
v_mvarCounter_576_ = lean_ctor_get(v_mctx_565_, 3);
v_lDecls_577_ = lean_ctor_get(v_mctx_565_, 4);
v_decls_578_ = lean_ctor_get(v_mctx_565_, 5);
v_userNames_579_ = lean_ctor_get(v_mctx_565_, 6);
v_lAssignment_580_ = lean_ctor_get(v_mctx_565_, 7);
v_eAssignment_581_ = lean_ctor_get(v_mctx_565_, 8);
v_dAssignment_582_ = lean_ctor_get(v_mctx_565_, 9);
v_instanceTypedMVars_583_ = lean_ctor_get(v_mctx_565_, 10);
v_isSharedCheck_597_ = !lean_is_exclusive(v_mctx_565_);
if (v_isSharedCheck_597_ == 0)
{
v___x_585_ = v_mctx_565_;
v_isShared_586_ = v_isSharedCheck_597_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_instanceTypedMVars_583_);
lean_inc(v_dAssignment_582_);
lean_inc(v_eAssignment_581_);
lean_inc(v_lAssignment_580_);
lean_inc(v_userNames_579_);
lean_inc(v_decls_578_);
lean_inc(v_lDecls_577_);
lean_inc(v_mvarCounter_576_);
lean_inc(v_lmvarCounter_575_);
lean_inc(v_levelAssignDepth_574_);
lean_inc(v_depth_573_);
lean_dec(v_mctx_565_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_597_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_587_ = lean_box(0);
v___x_588_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1___redArg(v_eAssignment_581_, v_mvarId_560_, v_val_561_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 8, v___x_588_);
v___x_590_ = v___x_585_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v_depth_573_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_levelAssignDepth_574_);
lean_ctor_set(v_reuseFailAlloc_596_, 2, v_lmvarCounter_575_);
lean_ctor_set(v_reuseFailAlloc_596_, 3, v_mvarCounter_576_);
lean_ctor_set(v_reuseFailAlloc_596_, 4, v_lDecls_577_);
lean_ctor_set(v_reuseFailAlloc_596_, 5, v_decls_578_);
lean_ctor_set(v_reuseFailAlloc_596_, 6, v_userNames_579_);
lean_ctor_set(v_reuseFailAlloc_596_, 7, v_lAssignment_580_);
lean_ctor_set(v_reuseFailAlloc_596_, 8, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_596_, 9, v_dAssignment_582_);
lean_ctor_set(v_reuseFailAlloc_596_, 10, v_instanceTypedMVars_583_);
v___x_590_ = v_reuseFailAlloc_596_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_592_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v___x_590_);
v___x_592_ = v___x_571_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_590_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_cache_566_);
lean_ctor_set(v_reuseFailAlloc_595_, 2, v_zetaDeltaFVarIds_567_);
lean_ctor_set(v_reuseFailAlloc_595_, 3, v_postponed_568_);
lean_ctor_set(v_reuseFailAlloc_595_, 4, v_diag_569_);
v___x_592_ = v_reuseFailAlloc_595_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_593_; uint8_t v_tag_594_; 
v___x_593_ = lean_st_ref_put(v___y_562_, v___x_592_);
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_594_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg___boxed(lean_object* v_mvarId_599_, lean_object* v_val_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(v_mvarId_599_, v_val_600_, v___y_601_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec(v___y_601_);
return v_res_603_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1(void){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__0));
v___x_606_ = l_Lean_stringToMessageData(v___x_605_);
return v___x_606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1(lean_object* v_mvarId_607_, lean_object* v___x_608_, lean_object* v_args_609_, uint8_t v_transparency_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v___y_616_; uint8_t v___y_617_; 
lean_inc(v___x_608_);
lean_inc(v_mvarId_607_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_607_, v___x_608_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
lean_object* v___y_618_; uint8_t v___y_619_; 
lean_dec(v___y_616_);
lean_inc(v_mvarId_607_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_607_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
if (v___y_619_ == 0)
{
lean_object* v___y_620_; uint8_t v___y_621_; 
lean_inc(v_mvarId_607_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_607_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v___y_622_; uint8_t v___y_623_; lean_object* v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v___y_620_, v___y_612_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
v___x_624_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go(v_args_609_, v_transparency_610_, v___y_622_, v___x_624_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; uint8_t v___y_634_; lean_object* v___y_647_; lean_object* v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v___y_682_; uint8_t v___y_683_; 
lean_inc(v___y_625_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___y_625_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
uint8_t v___x_684_; 
v___x_684_ = lean_unbox(v___y_682_);
lean_dec(v___y_682_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
lean_inc(v_mvarId_607_);
v___x_685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_685_, 0, v_mvarId_607_);
v___x_686_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___closed__1);
lean_inc(v___y_625_);
v___x_687_ = l_Lean_indentExpr(v___y_625_);
v___x_688_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_688_, 0, v___x_686_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
v___x_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_689_, 0, v___x_688_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_608_, v___x_685_, v___x_689_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
lean_dec_ref_known(v___x_689_, 1);
if (v___y_691_ == 0)
{
lean_dec(v___y_690_);
v___y_647_ = v___y_611_;
v___y_648_ = v___y_612_;
v___y_649_ = v___y_613_;
v___y_650_ = v___y_614_;
goto v___jp_646_;
}
else
{
uint8_t v_tag_692_; 
lean_dec(v___y_625_);
lean_dec(v___y_618_);
lean_dec_ref(v_args_609_);
lean_dec(v_mvarId_607_);
v_tag_692_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_692_};
return _res;
}
}
else
{
lean_dec(v___x_608_);
v___y_647_ = v___y_611_;
v___y_648_ = v___y_612_;
v___y_649_ = v___y_613_;
v___y_650_ = v___y_614_;
goto v___jp_646_;
}
}
else
{
uint8_t v_tag_693_; 
lean_dec(v___y_625_);
lean_dec(v___y_618_);
lean_dec_ref(v_args_609_);
lean_dec(v___x_608_);
lean_dec(v_mvarId_607_);
v_tag_693_ = 1;
struct lean_results_1 _res = {v___y_682_, v_tag_693_};
return _res;
}
v___jp_627_:
{
uint8_t v___x_635_; lean_object* v___y_636_; uint8_t v___y_637_; 
v___x_635_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_625_, v___y_618_, v___y_632_, v___y_629_, v___y_633_, v___y_631_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
lean_inc(v___y_636_);
v___x_638_ = l_Lean_mkAppN(v___y_636_, v___y_628_);
lean_dec_ref(v___y_628_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(v_mvarId_607_, v___x_638_, v___y_629_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
lean_dec(v___y_639_);
v___x_641_ = l_Lean_Expr_mvarId_x21(v___y_636_);
lean_dec(v___y_636_);
v___x_642_ = lean_box(0);
return l_Lean_Meta_introNCore(v___x_641_, v___y_630_, v___x_642_, v___y_634_, v___x_635_, v___y_632_, v___y_629_, v___y_633_, v___y_631_);
}
else
{
uint8_t v_tag_645_; 
lean_dec(v___y_630_);
lean_dec_ref(v___y_628_);
lean_dec(v_mvarId_607_);
v_tag_645_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_645_};
return _res;
}
}
v___jp_646_:
{
size_t v_sz_651_; size_t v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; uint8_t v___x_655_; 
v_sz_651_ = lean_array_size(v_args_609_);
v___x_652_ = ((size_t)0ULL);
lean_inc_ref(v_args_609_);
v___x_653_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__0(v_sz_651_, v___x_652_, v_args_609_);
v___x_654_ = lean_array_get_size(v_args_609_);
v___x_655_ = lean_nat_dec_lt(v___x_624_, v___x_654_);
if (v___x_655_ == 0)
{
lean_dec_ref(v_args_609_);
v___y_628_ = v___x_653_;
v___y_629_ = v___y_648_;
v___y_630_ = v___x_654_;
v___y_631_ = v___y_650_;
v___y_632_ = v___y_647_;
v___y_633_ = v___y_649_;
v___y_634_ = v___x_655_;
goto v___jp_627_;
}
else
{
if (v___x_655_ == 0)
{
lean_dec_ref(v_args_609_);
v___y_628_ = v___x_653_;
v___y_629_ = v___y_648_;
v___y_630_ = v___x_654_;
v___y_631_ = v___y_650_;
v___y_632_ = v___y_647_;
v___y_633_ = v___y_649_;
v___y_634_ = v___x_655_;
goto v___jp_627_;
}
else
{
size_t v___x_656_; uint8_t v___x_657_; 
v___x_656_ = lean_usize_of_nat(v___x_654_);
v___x_657_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__2(v_args_609_, v___x_652_, v___x_656_);
if (v___x_657_ == 0)
{
lean_dec_ref(v_args_609_);
v___y_628_ = v___x_653_;
v___y_629_ = v___y_648_;
v___y_630_ = v___x_654_;
v___y_631_ = v___y_650_;
v___y_632_ = v___y_647_;
v___y_633_ = v___y_649_;
v___y_634_ = v___x_657_;
goto v___jp_627_;
}
else
{
uint8_t v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___f_661_; lean_object* v___x_662_; lean_object* v___y_663_; uint8_t v___y_664_; 
v___x_658_ = 0;
v___x_659_ = lean_box(v___x_658_);
v___x_660_ = lean_box(v___x_657_);
v___f_661_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__0___boxed), 11, 4);
lean_closure_set(v___f_661_, 0, v_args_609_);
lean_closure_set(v___f_661_, 1, v___x_624_);
lean_closure_set(v___f_661_, 2, v___x_659_);
lean_closure_set(v___f_661_, 3, v___x_660_);
v___x_662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_662_, 0, v___x_654_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__3___redArg(v___y_625_, v___x_662_, v___f_661_, v___x_658_, v___x_658_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
lean_object* v_fst_665_; lean_object* v_snd_666_; lean_object* v___y_667_; uint8_t v___y_668_; 
v_fst_665_ = lean_ctor_get(v___y_663_, 0);
lean_inc(v_fst_665_);
v_snd_666_ = lean_ctor_get(v___y_663_, 1);
lean_inc(v_snd_666_);
lean_dec(v___y_663_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_snd_666_, v___y_618_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
if (v___y_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___y_672_; uint8_t v___y_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
lean_inc(v___y_667_);
v___x_669_ = l_Lean_mkAppN(v___y_667_, v___x_653_);
lean_dec_ref(v___x_653_);
lean_inc(v_fst_665_);
v___x_670_ = lean_array_mk(v_fst_665_);
v___x_671_ = l_Lean_mkAppN(v___x_669_, v___x_670_);
lean_dec_ref(v___x_670_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(v_mvarId_607_, v___x_671_, v___y_648_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
lean_dec(v___y_672_);
v___x_674_ = l_Lean_Expr_mvarId_x21(v___y_667_);
lean_dec(v___y_667_);
v___x_675_ = l_List_lengthTR___redArg(v_fst_665_);
lean_dec(v_fst_665_);
v___x_676_ = lean_nat_add(v___x_654_, v___x_675_);
lean_dec(v___x_675_);
v___x_677_ = lean_box(0);
return l_Lean_Meta_introNCore(v___x_674_, v___x_676_, v___x_677_, v___x_658_, v___x_657_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
}
else
{
uint8_t v_tag_680_; 
lean_dec(v_fst_665_);
lean_dec_ref(v___x_653_);
lean_dec(v_mvarId_607_);
v_tag_680_ = 1;
struct lean_results_1 _res = {v___y_667_, v_tag_680_};
return _res;
}
}
else
{
uint8_t v_tag_681_; 
lean_dec_ref(v___x_653_);
lean_dec(v___y_618_);
lean_dec(v_mvarId_607_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_663_, v_tag_681_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_694_; 
lean_dec(v___y_618_);
lean_dec_ref(v_args_609_);
lean_dec(v___x_608_);
lean_dec(v_mvarId_607_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_694_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
lean_dec(v___y_618_);
lean_dec_ref(v_args_609_);
lean_dec(v___x_608_);
lean_dec(v_mvarId_607_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_695_};
return _res;
}
}
else
{
uint8_t v_tag_696_; 
lean_dec_ref(v_args_609_);
lean_dec(v___x_608_);
lean_dec(v_mvarId_607_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_618_, v_tag_696_};
return _res;
}
}
else
{
uint8_t v_tag_697_; 
lean_dec_ref(v_args_609_);
lean_dec(v___x_608_);
lean_dec(v_mvarId_607_);
v_tag_697_ = 1;
struct lean_results_1 _res = {v___y_616_, v_tag_697_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___boxed(lean_object* v_mvarId_698_, lean_object* v___x_699_, lean_object* v_args_700_, lean_object* v_transparency_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
uint8_t v_transparency_boxed_707_; lean_object* v_res_708_; 
v_transparency_boxed_707_ = lean_unbox(v_transparency_701_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1(v_mvarId_698_, v___x_699_, v_args_700_, v_transparency_boxed_707_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec_ref(v___y_702_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(lean_object* v_mvarId_712_, lean_object* v_args_713_, uint8_t v_transparency_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___f_722_; 
v___x_720_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___closed__1));
v___x_721_ = lean_box(v_transparency_714_);
lean_inc(v_mvarId_712_);
v___f_722_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___lam__1___boxed), 9, 4);
lean_closure_set(v___f_722_, 0, v_mvarId_712_);
lean_closure_set(v___f_722_, 1, v___x_720_);
lean_closure_set(v___f_722_, 2, v_args_713_);
lean_closure_set(v___f_722_, 3, v___x_721_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__4___redArg(v_mvarId_712_, v___f_722_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore___boxed(lean_object* v_mvarId_725_, lean_object* v_args_726_, lean_object* v_transparency_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
uint8_t v_transparency_boxed_733_; lean_object* v_res_734_; 
v_transparency_boxed_733_ = lean_unbox(v_transparency_727_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(v_mvarId_725_, v_args_726_, v_transparency_boxed_733_, v_a_728_, v_a_729_, v_a_730_, v_a_731_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
return v_res_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1(lean_object* v_mvarId_735_, lean_object* v_val_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___redArg(v_mvarId_735_, v_val_736_, v___y_738_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1___boxed(lean_object* v_mvarId_744_, lean_object* v_val_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
lean_object* v_res_751_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1(v_mvarId_744_, v_val_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_);
v_res_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_751_, 0, _res.v0);
}
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1(lean_object* v_00_u03b2_752_, lean_object* v_x_753_, lean_object* v_x_754_, lean_object* v_x_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1___redArg(v_x_753_, v_x_754_, v_x_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4(lean_object* v_00_u03b2_757_, lean_object* v_x_758_, size_t v_x_759_, size_t v_x_760_, lean_object* v_x_761_, lean_object* v_x_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___redArg(v_x_758_, v_x_759_, v_x_760_, v_x_761_, v_x_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4___boxed(lean_object* v_00_u03b2_764_, lean_object* v_x_765_, lean_object* v_x_766_, lean_object* v_x_767_, lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
size_t v_x_4582__boxed_770_; size_t v_x_4583__boxed_771_; lean_object* v_res_772_; 
v_x_4582__boxed_770_ = lean_unbox_usize(v_x_766_);
lean_dec(v_x_766_);
v_x_4583__boxed_771_ = lean_unbox_usize(v_x_767_);
lean_dec(v_x_767_);
v_res_772_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4(v_00_u03b2_764_, v_x_765_, v_x_4582__boxed_770_, v_x_4583__boxed_771_, v_x_768_, v_x_769_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_773_, lean_object* v_n_774_, lean_object* v_k_775_, lean_object* v_v_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6___redArg(v_n_774_, v_k_775_, v_v_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7(lean_object* v_00_u03b2_778_, size_t v_depth_779_, lean_object* v_keys_780_, lean_object* v_vals_781_, lean_object* v_heq_782_, lean_object* v_i_783_, lean_object* v_entries_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___redArg(v_depth_779_, v_keys_780_, v_vals_781_, v_i_783_, v_entries_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v_00_u03b2_786_, lean_object* v_depth_787_, lean_object* v_keys_788_, lean_object* v_vals_789_, lean_object* v_heq_790_, lean_object* v_i_791_, lean_object* v_entries_792_){
_start:
{
size_t v_depth_boxed_793_; lean_object* v_res_794_; 
v_depth_boxed_793_ = lean_unbox_usize(v_depth_787_);
lean_dec(v_depth_787_);
v_res_794_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__7(v_00_u03b2_786_, v_depth_boxed_793_, v_keys_788_, v_vals_789_, v_heq_790_, v_i_791_, v_entries_792_);
lean_dec_ref(v_vals_789_);
lean_dec_ref(v_keys_788_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7(lean_object* v_00_u03b2_795_, lean_object* v_x_796_, lean_object* v_x_797_, lean_object* v_x_798_, lean_object* v_x_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_spec__1_spec__1_spec__4_spec__6_spec__7___redArg(v_x_796_, v_x_797_, v_x_798_, v_x_799_);
return v___x_800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_generalize(lean_object* v_mvarId_801_, lean_object* v_args_802_, uint8_t v_transparency_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
return l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(v_mvarId_801_, v_args_802_, v_transparency_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_generalize___boxed(lean_object* v_mvarId_811_, lean_object* v_args_812_, lean_object* v_transparency_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
uint8_t v_transparency_boxed_819_; lean_object* v_res_820_; 
v_transparency_boxed_819_ = lean_unbox(v_transparency_813_);
{
struct lean_results_1 _res = l_Lean_MVarId_generalize(v_mvarId_811_, v_args_812_, v_transparency_boxed_819_, v_a_814_, v_a_815_, v_a_816_, v_a_817_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v_a_817_);
lean_dec_ref(v_a_816_);
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
return v_res_820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2(lean_object* v_as_821_, size_t v_sz_822_, size_t v_i_823_, lean_object* v_b_824_){
_start:
{
uint8_t v___x_825_; 
v___x_825_ = lean_usize_dec_lt(v_i_823_, v_sz_822_);
if (v___x_825_ == 0)
{
return v_b_824_;
}
else
{
lean_object* v_snd_826_; lean_object* v_fst_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_860_; 
v_snd_826_ = lean_ctor_get(v_b_824_, 1);
v_fst_827_ = lean_ctor_get(v_b_824_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v_b_824_);
if (v_isSharedCheck_860_ == 0)
{
v___x_829_ = v_b_824_;
v_isShared_830_ = v_isSharedCheck_860_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_snd_826_);
lean_inc(v_fst_827_);
lean_dec(v_b_824_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_860_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v_array_831_; lean_object* v_start_832_; lean_object* v_stop_833_; uint8_t v___x_834_; 
v_array_831_ = lean_ctor_get(v_snd_826_, 0);
v_start_832_ = lean_ctor_get(v_snd_826_, 1);
v_stop_833_ = lean_ctor_get(v_snd_826_, 2);
v___x_834_ = lean_nat_dec_lt(v_start_832_, v_stop_833_);
if (v___x_834_ == 0)
{
lean_object* v___x_836_; 
if (v_isShared_830_ == 0)
{
v___x_836_ = v___x_829_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_fst_827_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_snd_826_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
return v___x_836_;
}
}
else
{
lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_856_; 
lean_inc(v_stop_833_);
lean_inc(v_start_832_);
lean_inc_ref(v_array_831_);
v_isSharedCheck_856_ = !lean_is_exclusive(v_snd_826_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; lean_object* v_unused_858_; lean_object* v_unused_859_; 
v_unused_857_ = lean_ctor_get(v_snd_826_, 2);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_snd_826_, 1);
lean_dec(v_unused_858_);
v_unused_859_ = lean_ctor_get(v_snd_826_, 0);
lean_dec(v_unused_859_);
v___x_839_ = v_snd_826_;
v_isShared_840_ = v_isSharedCheck_856_;
goto v_resetjp_838_;
}
else
{
lean_dec(v_snd_826_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_856_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v_a_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
v_a_841_ = lean_array_uget_borrowed(v_as_821_, v_i_823_);
v___x_842_ = lean_array_fget(v_array_831_, v_start_832_);
v___x_843_ = lean_unsigned_to_nat(1u);
v___x_844_ = lean_nat_add(v_start_832_, v___x_843_);
lean_dec(v_start_832_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v___x_844_);
v___x_846_ = v___x_839_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_array_831_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_855_, 2, v_stop_833_);
v___x_846_ = v_reuseFailAlloc_855_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_847_ = l_Lean_mkFVar(v___x_842_);
lean_inc(v_a_841_);
v___x_848_ = l_Lean_Meta_FVarSubst_insert(v_fst_827_, v_a_841_, v___x_847_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_846_);
lean_ctor_set(v___x_829_, 0, v___x_848_);
v___x_850_ = v___x_829_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v___x_846_);
v___x_850_ = v_reuseFailAlloc_854_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
size_t v___x_851_; size_t v___x_852_; 
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_add(v_i_823_, v___x_851_);
v_i_823_ = v___x_852_;
v_b_824_ = v___x_850_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2___boxed(lean_object* v_as_861_, lean_object* v_sz_862_, lean_object* v_i_863_, lean_object* v_b_864_){
_start:
{
size_t v_sz_boxed_865_; size_t v_i_boxed_866_; lean_object* v_res_867_; 
v_sz_boxed_865_ = lean_unbox_usize(v_sz_862_);
lean_dec(v_sz_862_);
v_i_boxed_866_ = lean_unbox_usize(v_i_863_);
lean_dec(v_i_863_);
v_res_867_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2(v_as_861_, v_sz_boxed_865_, v_i_boxed_866_, v_b_864_);
lean_dec_ref(v_as_861_);
return v_res_867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg(size_t v_sz_868_, size_t v_i_869_, lean_object* v_bs_870_, lean_object* v___y_871_){
_start:
{
uint8_t v___x_873_; 
v___x_873_ = lean_usize_dec_lt(v_i_869_, v_sz_868_);
if (v___x_873_ == 0)
{
uint8_t v_tag_874_; 
v_tag_874_ = 0;
struct lean_results_1 _res = {v_bs_870_, v_tag_874_};
return _res;
}
else
{
lean_object* v_v_875_; lean_object* v_expr_876_; lean_object* v_xName_x3f_877_; lean_object* v_hName_x3f_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_895_; 
v_v_875_ = lean_array_uget(v_bs_870_, v_i_869_);
v_expr_876_ = lean_ctor_get(v_v_875_, 0);
v_xName_x3f_877_ = lean_ctor_get(v_v_875_, 1);
v_hName_x3f_878_ = lean_ctor_get(v_v_875_, 2);
v_isSharedCheck_895_ = !lean_is_exclusive(v_v_875_);
if (v_isSharedCheck_895_ == 0)
{
v___x_880_ = v_v_875_;
v_isShared_881_ = v_isSharedCheck_895_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_hName_x3f_878_);
lean_inc(v_xName_x3f_877_);
lean_inc(v_expr_876_);
lean_dec(v_v_875_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_895_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v_bs_x27_883_; lean_object* v___y_884_; uint8_t v___y_885_; 
v___x_882_ = lean_unsigned_to_nat(0u);
v_bs_x27_883_ = lean_array_uset(v_bs_870_, v_i_869_, v___x_882_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v_expr_876_, v___y_871_);
v___y_884_ = _res.v0;
v___y_885_ = _res.v1;
}
if (v___y_885_ == 0)
{
lean_object* v___x_887_; 
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 0, v___y_884_);
v___x_887_ = v___x_880_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___y_884_);
lean_ctor_set(v_reuseFailAlloc_893_, 1, v_xName_x3f_877_);
lean_ctor_set(v_reuseFailAlloc_893_, 2, v_hName_x3f_878_);
v___x_887_ = v_reuseFailAlloc_893_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
size_t v___x_888_; size_t v___x_889_; lean_object* v___x_890_; 
v___x_888_ = ((size_t)1ULL);
v___x_889_ = lean_usize_add(v_i_869_, v___x_888_);
v___x_890_ = lean_array_uset(v_bs_x27_883_, v_i_869_, v___x_887_);
v_i_869_ = v___x_889_;
v_bs_870_ = v___x_890_;
goto _start;
}
}
else
{
uint8_t v_tag_894_; 
lean_dec_ref(v_bs_x27_883_);
lean_del_object(v___x_880_);
lean_dec(v_hName_x3f_878_);
lean_dec(v_xName_x3f_877_);
v_tag_894_ = 1;
struct lean_results_1 _res = {v___y_884_, v_tag_894_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg___boxed(lean_object* v_sz_896_, lean_object* v_i_897_, lean_object* v_bs_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
size_t v_sz_boxed_901_; size_t v_i_boxed_902_; lean_object* v_res_903_; 
v_sz_boxed_901_ = lean_unbox_usize(v_sz_896_);
lean_dec(v_sz_896_);
v_i_boxed_902_ = lean_unbox_usize(v_i_897_);
lean_dec(v_i_897_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg(v_sz_boxed_901_, v_i_boxed_902_, v_bs_898_, v___y_899_);
v_res_903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_903_, 0, _res.v0);
}
lean_dec(v___y_899_);
return v_res_903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1(uint8_t v_transparency_904_, lean_object* v_a_905_, lean_object* v_as_906_, size_t v_i_907_, size_t v_stop_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
uint8_t v___x_914_; 
v___x_914_ = lean_usize_dec_eq(v_i_907_, v_stop_908_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; lean_object* v_expr_916_; lean_object* v___x_917_; uint8_t v_transparency_918_; uint8_t v___x_919_; lean_object* v___y_921_; lean_object* v___x_932_; uint8_t v___x_933_; 
v___x_915_ = lean_array_uget_borrowed(v_as_906_, v_i_907_);
v_expr_916_ = lean_ctor_get(v___x_915_, 0);
v___x_917_ = l_Lean_Meta_Context_config(v___y_909_);
v_transparency_918_ = lean_ctor_get_uint8(v___x_917_, 9);
lean_dec_ref(v___x_917_);
v___x_919_ = 1;
v___x_932_ = lean_box(0);
v___x_933_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_918_, v_transparency_904_);
if (v___x_933_ == 0)
{
lean_object* v_keyedConfig_934_; uint8_t v_trackZetaDelta_935_; lean_object* v_zetaDeltaSet_936_; lean_object* v_lctx_937_; lean_object* v_localInstances_938_; lean_object* v_defEqCtx_x3f_939_; lean_object* v_synthPendingDepth_940_; lean_object* v_customCanUnfoldPredicate_x3f_941_; uint8_t v_univApprox_942_; uint8_t v_inTypeClassResolution_943_; uint8_t v_cacheInferType_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v_keyedConfig_934_ = lean_ctor_get(v___y_909_, 0);
v_trackZetaDelta_935_ = lean_ctor_get_uint8(v___y_909_, sizeof(void*)*7);
v_zetaDeltaSet_936_ = lean_ctor_get(v___y_909_, 1);
v_lctx_937_ = lean_ctor_get(v___y_909_, 2);
v_localInstances_938_ = lean_ctor_get(v___y_909_, 3);
v_defEqCtx_x3f_939_ = lean_ctor_get(v___y_909_, 4);
v_synthPendingDepth_940_ = lean_ctor_get(v___y_909_, 5);
v_customCanUnfoldPredicate_x3f_941_ = lean_ctor_get(v___y_909_, 6);
v_univApprox_942_ = lean_ctor_get_uint8(v___y_909_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_943_ = lean_ctor_get_uint8(v___y_909_, sizeof(void*)*7 + 2);
v_cacheInferType_944_ = lean_ctor_get_uint8(v___y_909_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_934_);
v___x_945_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_904_, v_keyedConfig_934_);
lean_inc(v_customCanUnfoldPredicate_x3f_941_);
lean_inc(v_synthPendingDepth_940_);
lean_inc(v_defEqCtx_x3f_939_);
lean_inc_ref(v_localInstances_938_);
lean_inc_ref(v_lctx_937_);
lean_inc(v_zetaDeltaSet_936_);
v___x_946_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set(v___x_946_, 1, v_zetaDeltaSet_936_);
lean_ctor_set(v___x_946_, 2, v_lctx_937_);
lean_ctor_set(v___x_946_, 3, v_localInstances_938_);
lean_ctor_set(v___x_946_, 4, v_defEqCtx_x3f_939_);
lean_ctor_set(v___x_946_, 5, v_synthPendingDepth_940_);
lean_ctor_set(v___x_946_, 6, v_customCanUnfoldPredicate_x3f_941_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*7, v_trackZetaDelta_935_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*7 + 1, v_univApprox_942_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*7 + 2, v_inTypeClassResolution_943_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*7 + 3, v_cacheInferType_944_);
lean_inc_ref(v_expr_916_);
lean_inc_ref(v_a_905_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v_a_905_, v_expr_916_, v___x_932_, v___x_946_, v___y_910_, v___y_911_, v___y_912_);
v___x_947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_947_, 0, _res.v0);
}
lean_dec_ref_known(v___x_946_, 7);
v___y_921_ = v___x_947_;
goto v___jp_920_;
}
else
{
lean_object* v___x_948_; 
lean_inc_ref(v_expr_916_);
lean_inc_ref(v_a_905_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v_a_905_, v_expr_916_, v___x_932_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
v___x_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_948_, 0, _res.v0);
}
v___y_921_ = v___x_948_;
goto v___jp_920_;
}
v___jp_920_:
{
if (lean_ptr_tag(v___y_921_) == 0)
{
lean_object* v_a_922_; uint8_t v___x_923_; 
v_a_922_ = lean_ctor_get(v___y_921_, 0);
lean_inc(v_a_922_);
lean_dec_ref_known(v___y_921_, 1);
v___x_923_ = l_Lean_Expr_hasLooseBVars(v_a_922_);
lean_dec(v_a_922_);
if (v___x_923_ == 0)
{
size_t v___x_924_; size_t v___x_925_; 
v___x_924_ = ((size_t)1ULL);
v___x_925_ = lean_usize_add(v_i_907_, v___x_924_);
v_i_907_ = v___x_925_;
goto _start;
}
else
{
uint8_t v_tag_928_; lean_object* v___x_929_; 
lean_dec_ref(v_a_905_);
v_tag_928_ = 0;
v___x_929_ = lean_box(v___x_919_);
struct lean_results_1 _res = {v___x_929_, v_tag_928_};
return _res;
}
}
else
{
lean_object* v_a_930_; uint8_t v_tag_931_; 
lean_dec_ref(v_a_905_);
v_a_930_ = lean_ctor_get(v___y_921_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___y_921_, 1);
v_tag_931_ = 1;
struct lean_results_1 _res = {v_a_930_, v_tag_931_};
return _res;
}
}
}
else
{
uint8_t v___x_949_; uint8_t v_tag_950_; lean_object* v___x_951_; 
lean_dec_ref(v_a_905_);
v___x_949_ = 0;
v_tag_950_ = 0;
v___x_951_ = lean_box(v___x_949_);
struct lean_results_1 _res = {v___x_951_, v_tag_950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1___boxed(lean_object* v_transparency_952_, lean_object* v_a_953_, lean_object* v_as_954_, lean_object* v_i_955_, lean_object* v_stop_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
uint8_t v_transparency_boxed_962_; size_t v_i_boxed_963_; size_t v_stop_boxed_964_; lean_object* v_res_965_; 
v_transparency_boxed_962_ = lean_unbox(v_transparency_952_);
v_i_boxed_963_ = lean_unbox_usize(v_i_955_);
lean_dec(v_i_955_);
v_stop_boxed_964_ = lean_unbox_usize(v_stop_956_);
lean_dec(v_stop_956_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1(v_transparency_boxed_962_, v_a_953_, v_as_954_, v_i_boxed_963_, v_stop_boxed_964_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v_res_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_965_, 0, _res.v0);
}
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec_ref(v_as_954_);
return v_res_965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3(lean_object* v_a_966_, uint8_t v_transparency_967_, lean_object* v_as_968_, size_t v_i_969_, size_t v_stop_970_, lean_object* v_b_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v_a_978_; uint8_t v___x_983_; 
v___x_983_ = lean_usize_dec_eq(v_i_969_, v_stop_970_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___y_985_; uint8_t v___y_986_; 
v___x_984_ = lean_array_uget_borrowed(v_as_968_, v_i_969_);
lean_inc(v___x_984_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_984_, v___y_972_, v___y_974_, v___y_975_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
if (v___y_986_ == 0)
{
lean_object* v___y_987_; uint8_t v___y_988_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v___y_985_, v___y_973_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_989_ = lean_unsigned_to_nat(0u);
v___x_990_ = lean_array_get_size(v_a_966_);
v___x_991_ = lean_nat_dec_lt(v___x_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_dec(v___y_987_);
v_a_978_ = v_b_971_;
goto v___jp_977_;
}
else
{
if (v___x_991_ == 0)
{
lean_dec(v___y_987_);
v_a_978_ = v_b_971_;
goto v___jp_977_;
}
else
{
size_t v___x_992_; size_t v___x_993_; lean_object* v___y_994_; uint8_t v___y_995_; 
v___x_992_ = ((size_t)0ULL);
v___x_993_ = lean_usize_of_nat(v___x_990_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1(v_transparency_967_, v___y_987_, v_a_966_, v___x_992_, v___x_993_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
v___y_994_ = _res.v0;
v___y_995_ = _res.v1;
}
if (v___y_995_ == 0)
{
uint8_t v___x_996_; 
v___x_996_ = lean_unbox(v___y_994_);
lean_dec(v___y_994_);
if (v___x_996_ == 0)
{
v_a_978_ = v_b_971_;
goto v___jp_977_;
}
else
{
lean_object* v___x_997_; 
lean_inc(v___x_984_);
v___x_997_ = lean_array_push(v_b_971_, v___x_984_);
v_a_978_ = v___x_997_;
goto v___jp_977_;
}
}
else
{
uint8_t v_tag_998_; 
lean_dec_ref(v_b_971_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_994_, v_tag_998_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_999_; 
lean_dec_ref(v_b_971_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v___y_987_, v_tag_999_};
return _res;
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec_ref(v_b_971_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_985_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1001_; 
v_tag_1001_ = 0;
struct lean_results_1 _res = {v_b_971_, v_tag_1001_};
return _res;
}
v___jp_977_:
{
size_t v___x_979_; size_t v___x_980_; 
v___x_979_ = ((size_t)1ULL);
v___x_980_ = lean_usize_add(v_i_969_, v___x_979_);
v_i_969_ = v___x_980_;
v_b_971_ = v_a_978_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3___boxed(lean_object* v_a_1002_, lean_object* v_transparency_1003_, lean_object* v_as_1004_, lean_object* v_i_1005_, lean_object* v_stop_1006_, lean_object* v_b_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
uint8_t v_transparency_boxed_1013_; size_t v_i_boxed_1014_; size_t v_stop_boxed_1015_; lean_object* v_res_1016_; 
v_transparency_boxed_1013_ = lean_unbox(v_transparency_1003_);
v_i_boxed_1014_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_stop_boxed_1015_ = lean_unbox_usize(v_stop_1006_);
lean_dec(v_stop_1006_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3(v_a_1002_, v_transparency_boxed_1013_, v_as_1004_, v_i_boxed_1014_, v_stop_boxed_1015_, v_b_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v_as_1004_);
lean_dec_ref(v_a_1002_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3(uint8_t v_transparency_1017_, lean_object* v_a_1018_, lean_object* v_as_1019_, size_t v_i_1020_, size_t v_stop_1021_, lean_object* v_b_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
lean_object* v_a_1029_; uint8_t v___x_1034_; 
v___x_1034_ = lean_usize_dec_eq(v_i_1020_, v_stop_1021_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; 
v___x_1035_ = lean_array_uget_borrowed(v_as_1019_, v_i_1020_);
lean_inc(v___x_1035_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_1035_, v___y_1023_, v___y_1025_, v___y_1026_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
if (v___y_1037_ == 0)
{
lean_object* v___y_1038_; uint8_t v___y_1039_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore_go_spec__0___redArg(v___y_1036_, v___y_1024_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1040_ = lean_unsigned_to_nat(0u);
v___x_1041_ = lean_array_get_size(v_a_1018_);
v___x_1042_ = lean_nat_dec_lt(v___x_1040_, v___x_1041_);
if (v___x_1042_ == 0)
{
lean_dec(v___y_1038_);
v_a_1029_ = v_b_1022_;
goto v___jp_1028_;
}
else
{
if (v___x_1042_ == 0)
{
lean_dec(v___y_1038_);
v_a_1029_ = v_b_1022_;
goto v___jp_1028_;
}
else
{
size_t v___x_1043_; size_t v___x_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
v___x_1043_ = ((size_t)0ULL);
v___x_1044_ = lean_usize_of_nat(v___x_1041_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MVarId_generalizeHyp_spec__1(v_transparency_1017_, v___y_1038_, v_a_1018_, v___x_1043_, v___x_1044_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
uint8_t v___x_1047_; 
v___x_1047_ = lean_unbox(v___y_1045_);
lean_dec(v___y_1045_);
if (v___x_1047_ == 0)
{
v_a_1029_ = v_b_1022_;
goto v___jp_1028_;
}
else
{
lean_object* v___x_1048_; 
lean_inc(v___x_1035_);
v___x_1048_ = lean_array_push(v_b_1022_, v___x_1035_);
v_a_1029_ = v___x_1048_;
goto v___jp_1028_;
}
}
else
{
uint8_t v_tag_1049_; 
lean_dec_ref(v_b_1022_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1049_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1050_; 
lean_dec_ref(v_b_1022_);
v_tag_1050_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1050_};
return _res;
}
}
else
{
uint8_t v_tag_1051_; 
lean_dec_ref(v_b_1022_);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___y_1036_, v_tag_1051_};
return _res;
}
}
else
{
uint8_t v_tag_1052_; 
v_tag_1052_ = 0;
struct lean_results_1 _res = {v_b_1022_, v_tag_1052_};
return _res;
}
v___jp_1028_:
{
size_t v___x_1030_; size_t v___x_1031_; 
v___x_1030_ = ((size_t)1ULL);
v___x_1031_ = lean_usize_add(v_i_1020_, v___x_1030_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3_spec__3(v_a_1018_, v_transparency_1017_, v_as_1019_, v___x_1031_, v_stop_1021_, v_a_1029_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3___boxed(lean_object* v_transparency_1053_, lean_object* v_a_1054_, lean_object* v_as_1055_, lean_object* v_i_1056_, lean_object* v_stop_1057_, lean_object* v_b_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
uint8_t v_transparency_boxed_1064_; size_t v_i_boxed_1065_; size_t v_stop_boxed_1066_; lean_object* v_res_1067_; 
v_transparency_boxed_1064_ = lean_unbox(v_transparency_1053_);
v_i_boxed_1065_ = lean_unbox_usize(v_i_1056_);
lean_dec(v_i_1056_);
v_stop_boxed_1066_ = lean_unbox_usize(v_stop_1057_);
lean_dec(v_stop_1057_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3(v_transparency_boxed_1064_, v_a_1054_, v_as_1055_, v_i_boxed_1065_, v_stop_boxed_1066_, v_b_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec_ref(v_as_1055_);
lean_dec_ref(v_a_1054_);
return v_res_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_generalizeHyp(lean_object* v_mvarId_1070_, lean_object* v_args_1071_, lean_object* v_hyps_1072_, lean_object* v_fvarSubst_1073_, uint8_t v_transparency_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1080_ = lean_array_get_size(v_hyps_1072_);
v___x_1081_ = lean_unsigned_to_nat(0u);
v___x_1082_ = lean_nat_dec_eq(v___x_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
uint8_t v___x_1083_; size_t v_sz_1084_; size_t v___x_1085_; lean_object* v___y_1086_; uint8_t v___y_1087_; 
v___x_1083_ = 1;
v_sz_1084_ = lean_array_size(v_args_1071_);
v___x_1085_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg(v_sz_1084_, v___x_1085_, v_args_1071_, v_a_1076_);
v___y_1086_ = _res.v0;
v___y_1087_ = _res.v1;
}
if (v___y_1087_ == 0)
{
lean_object* v_a_1089_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_1135_ = ((lean_object*)(l_Lean_MVarId_generalizeHyp___closed__0));
v___x_1136_ = lean_nat_dec_lt(v___x_1081_, v___x_1080_);
if (v___x_1136_ == 0)
{
v_a_1089_ = v___x_1135_;
goto v___jp_1088_;
}
else
{
size_t v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v___x_1137_ = lean_usize_of_nat(v___x_1080_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_generalizeHyp_spec__3(v_transparency_1074_, v___y_1086_, v_hyps_1072_, v___x_1085_, v___x_1137_, v___x_1135_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
v_a_1089_ = v___y_1138_;
goto v___jp_1088_;
}
else
{
uint8_t v_tag_1140_; 
lean_dec(v___y_1086_);
lean_dec(v_fvarSubst_1073_);
lean_dec(v_mvarId_1070_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1140_};
return _res;
}
}
v___jp_1088_:
{
lean_object* v___y_1090_; uint8_t v___y_1091_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_1070_, v_a_1089_, v___x_1083_, v___x_1082_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1090_ = _res.v0;
v___y_1091_ = _res.v1;
}
if (v___y_1091_ == 0)
{
lean_object* v_fst_1092_; lean_object* v_snd_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v_fst_1092_ = lean_ctor_get(v___y_1090_, 0);
lean_inc(v_fst_1092_);
v_snd_1093_ = lean_ctor_get(v___y_1090_, 1);
lean_inc(v_snd_1093_);
lean_dec(v___y_1090_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(v_snd_1093_, v___y_1086_, v_transparency_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v_fst_1096_; lean_object* v_snd_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1132_; 
v_fst_1096_ = lean_ctor_get(v___y_1094_, 0);
v_snd_1097_ = lean_ctor_get(v___y_1094_, 1);
v_isSharedCheck_1132_ = !lean_is_exclusive(v___y_1094_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1099_ = v___y_1094_;
v_isShared_1100_ = v_isSharedCheck_1132_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_snd_1097_);
lean_inc(v_fst_1096_);
lean_dec(v___y_1094_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1132_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v___x_1101_ = lean_array_get_size(v_fst_1092_);
v___x_1102_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_1097_, v___x_1101_, v___x_1102_, v___x_1082_, v___x_1083_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v_fst_1105_; lean_object* v_snd_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1130_; 
v_fst_1105_ = lean_ctor_get(v___y_1103_, 0);
v_snd_1106_ = lean_ctor_get(v___y_1103_, 1);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___y_1103_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1108_ = v___y_1103_;
v_isShared_1109_ = v_isSharedCheck_1130_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_snd_1106_);
lean_inc(v_fst_1105_);
lean_dec(v___y_1103_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1130_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1113_; 
v___x_1110_ = lean_array_get_size(v_fst_1105_);
v___x_1111_ = l_Array_toSubarray___redArg(v_fst_1105_, v___x_1081_, v___x_1110_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 1, v___x_1111_);
lean_ctor_set(v___x_1108_, 0, v_fvarSubst_1073_);
v___x_1113_ = v___x_1108_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_fvarSubst_1073_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v___x_1111_);
v___x_1113_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
size_t v_sz_1114_; lean_object* v___x_1115_; lean_object* v_fst_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1127_; 
v_sz_1114_ = lean_array_size(v_fst_1092_);
v___x_1115_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_generalizeHyp_spec__2(v_fst_1092_, v_sz_1114_, v___x_1085_, v___x_1113_);
lean_dec(v_fst_1092_);
v_fst_1116_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1127_ == 0)
{
lean_object* v_unused_1128_; 
v_unused_1128_ = lean_ctor_get(v___x_1115_, 1);
lean_dec(v_unused_1128_);
v___x_1118_ = v___x_1115_;
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_fst_1116_);
lean_dec(v___x_1115_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1121_; 
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 1, v_snd_1106_);
lean_ctor_set(v___x_1118_, 0, v_fst_1096_);
v___x_1121_ = v___x_1118_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_fst_1096_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_snd_1106_);
v___x_1121_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
lean_object* v___x_1123_; 
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v___x_1121_);
lean_ctor_set(v___x_1099_, 0, v_fst_1116_);
v___x_1123_ = v___x_1099_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_fst_1116_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
uint8_t v_tag_1124_; 
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1131_; 
lean_del_object(v___x_1099_);
lean_dec(v_fst_1096_);
lean_dec(v_fst_1092_);
lean_dec(v_fvarSubst_1073_);
v_tag_1131_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1131_};
return _res;
}
}
}
else
{
uint8_t v_tag_1133_; 
lean_dec(v_fst_1092_);
lean_dec(v_fvarSubst_1073_);
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1133_};
return _res;
}
}
else
{
uint8_t v_tag_1134_; 
lean_dec(v___y_1086_);
lean_dec(v_fvarSubst_1073_);
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1090_, v_tag_1134_};
return _res;
}
}
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v_fvarSubst_1073_);
lean_dec(v_mvarId_1070_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1086_, v_tag_1141_};
return _res;
}
}
else
{
lean_object* v___y_1142_; uint8_t v___y_1143_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Generalize_0__Lean_Meta_generalizeCore(v_mvarId_1070_, v_args_1071_, v_transparency_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
lean_object* v___x_1144_; uint8_t v_tag_1145_; 
v___x_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1144_, 0, v_fvarSubst_1073_);
lean_ctor_set(v___x_1144_, 1, v___y_1142_);
v_tag_1145_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1145_};
return _res;
}
else
{
uint8_t v_tag_1146_; 
lean_dec(v_fvarSubst_1073_);
v_tag_1146_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1146_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_generalizeHyp___boxed(lean_object* v_mvarId_1147_, lean_object* v_args_1148_, lean_object* v_hyps_1149_, lean_object* v_fvarSubst_1150_, lean_object* v_transparency_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
uint8_t v_transparency_boxed_1157_; lean_object* v_res_1158_; 
v_transparency_boxed_1157_ = lean_unbox(v_transparency_1151_);
{
struct lean_results_1 _res = l_Lean_MVarId_generalizeHyp(v_mvarId_1147_, v_args_1148_, v_hyps_1149_, v_fvarSubst_1150_, v_transparency_boxed_1157_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec(v_a_1153_);
lean_dec_ref(v_a_1152_);
lean_dec_ref(v_hyps_1149_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0(size_t v_sz_1159_, size_t v_i_1160_, lean_object* v_bs_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___redArg(v_sz_1159_, v_i_1160_, v_bs_1161_, v___y_1163_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0___boxed(lean_object* v_sz_1169_, lean_object* v_i_1170_, lean_object* v_bs_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
size_t v_sz_boxed_1177_; size_t v_i_boxed_1178_; lean_object* v_res_1179_; 
v_sz_boxed_1177_ = lean_unbox_usize(v_sz_1169_);
lean_dec(v_sz_1169_);
v_i_boxed_1178_ = lean_unbox_usize(v_i_1170_);
lean_dec(v_i_1170_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_generalizeHyp_spec__0(v_sz_boxed_1177_, v_i_boxed_1178_, v_bs_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v_res_1179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1179_, 0, _res.v0);
}
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
return v_res_1179_;
}
}
lean_object* runtime_initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Generalize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_instInhabitedGeneralizeArg_default = _init_l_Lean_Meta_instInhabitedGeneralizeArg_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedGeneralizeArg_default);
l_Lean_Meta_instInhabitedGeneralizeArg = _init_l_Lean_Meta_instInhabitedGeneralizeArg();
lean_mark_persistent(l_Lean_Meta_instInhabitedGeneralizeArg);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Generalize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Generalize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Generalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Generalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Generalize(builtin);
}
#ifdef __cplusplus
}
#endif
