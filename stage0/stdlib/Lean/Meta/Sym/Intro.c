// Lean compiler output
// Module: Lean.Meta.Sym.Intro
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Tactic.Intro import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.IsClass import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InstantiateMVarsS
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_LocalDeclKind_ofBinderName(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkAppBVars(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1_value;
static const lean_array_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_introN(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(lean_object* v_max_1_, lean_object* v_i_2_, lean_object* v_type_3_, lean_object* v_body_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_nat_dec_le(v_max_1_, v_i_2_);
if (v___x_5_ == 0)
{
switch(lean_ptr_tag(v_type_3_))
{
case 10:
{
lean_object* v_expr_6_; 
v_expr_6_ = lean_ctor_get(v_type_3_, 1);
lean_inc_ref(v_expr_6_);
lean_dec_ref_known(v_type_3_, 2);
v_type_3_ = v_expr_6_;
goto _start;
}
case 7:
{
lean_object* v_binderName_8_; lean_object* v_binderType_9_; lean_object* v_body_10_; uint8_t v_binderInfo_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v_binderName_8_ = lean_ctor_get(v_type_3_, 0);
lean_inc(v_binderName_8_);
v_binderType_9_ = lean_ctor_get(v_type_3_, 1);
lean_inc_ref(v_binderType_9_);
v_body_10_ = lean_ctor_get(v_type_3_, 2);
lean_inc_ref(v_body_10_);
v_binderInfo_11_ = lean_ctor_get_uint8(v_type_3_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_3_, 3);
v___x_12_ = lean_unsigned_to_nat(1u);
v___x_13_ = lean_nat_add(v_i_2_, v___x_12_);
v___x_14_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(v_max_1_, v___x_13_, v_body_10_, v_body_4_);
lean_dec(v___x_13_);
v___x_15_ = l_Lean_mkLambda(v_binderName_8_, v_binderInfo_11_, v_binderType_9_, v___x_14_);
return v___x_15_;
}
case 8:
{
lean_object* v_declName_16_; lean_object* v_type_17_; lean_object* v_value_18_; lean_object* v_body_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v_declName_16_ = lean_ctor_get(v_type_3_, 0);
lean_inc(v_declName_16_);
v_type_17_ = lean_ctor_get(v_type_3_, 1);
lean_inc_ref(v_type_17_);
v_value_18_ = lean_ctor_get(v_type_3_, 2);
lean_inc_ref(v_value_18_);
v_body_19_ = lean_ctor_get(v_type_3_, 3);
lean_inc_ref(v_body_19_);
lean_dec_ref_known(v_type_3_, 4);
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = lean_nat_add(v_i_2_, v___x_20_);
v___x_22_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(v_max_1_, v___x_21_, v_body_19_, v_body_4_);
lean_dec(v___x_21_);
v___x_23_ = l_Lean_Expr_letE___override(v_declName_16_, v_type_17_, v_value_18_, v___x_22_, v___x_5_);
return v___x_23_;
}
default: 
{
lean_dec_ref(v_type_3_);
lean_inc_ref(v_body_4_);
return v_body_4_;
}
}
}
else
{
lean_dec_ref(v_type_3_);
lean_inc_ref(v_body_4_);
return v_body_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop___boxed(lean_object* v_max_24_, lean_object* v_i_25_, lean_object* v_type_26_, lean_object* v_body_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(v_max_24_, v_i_25_, v_type_26_, v_body_27_);
lean_dec_ref(v_body_27_);
lean_dec(v_i_25_);
lean_dec(v_max_24_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkAppBVars(lean_object* v_e_29_, lean_object* v_n_30_){
_start:
{
lean_object* v_zero_31_; uint8_t v_isZero_32_; 
v_zero_31_ = lean_unsigned_to_nat(0u);
v_isZero_32_ = lean_nat_dec_eq(v_n_30_, v_zero_31_);
if (v_isZero_32_ == 1)
{
lean_dec(v_n_30_);
return v_e_29_;
}
else
{
lean_object* v_one_33_; lean_object* v_n_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v_one_33_ = lean_unsigned_to_nat(1u);
v_n_34_ = lean_nat_sub(v_n_30_, v_one_33_);
lean_dec(v_n_30_);
lean_inc(v_n_34_);
v___x_35_ = l_Lean_mkBVar(v_n_34_);
v___x_36_ = l_Lean_Expr_app___override(v_e_29_, v___x_35_);
v_e_29_ = v___x_36_;
v_n_30_ = v_n_34_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(lean_object* v_fvarId_38_, lean_object* v___y_39_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Expr_fvar___override(v_fvarId_38_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_41_, v___y_39_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg___boxed(lean_object* v_fvarId_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_fvarId_44_, v___y_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v___y_45_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(lean_object* v_fvarId_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_fvarId_48_, v___y_50_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___boxed(lean_object* v_fvarId_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(v_fvarId_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(size_t v_sz_67_, size_t v_i_68_, lean_object* v_bs_69_){
_start:
{
uint8_t v___x_70_; 
v___x_70_ = lean_usize_dec_lt(v_i_68_, v_sz_67_);
if (v___x_70_ == 0)
{
return v_bs_69_;
}
else
{
lean_object* v_v_71_; lean_object* v___x_72_; lean_object* v_bs_x27_73_; lean_object* v___x_74_; size_t v___x_75_; size_t v___x_76_; lean_object* v___x_77_; 
v_v_71_ = lean_array_uget(v_bs_69_, v_i_68_);
v___x_72_ = lean_unsigned_to_nat(0u);
v_bs_x27_73_ = lean_array_uset(v_bs_69_, v_i_68_, v___x_72_);
v___x_74_ = l_Lean_Expr_fvarId_x21(v_v_71_);
lean_dec(v_v_71_);
v___x_75_ = ((size_t)1ULL);
v___x_76_ = lean_usize_add(v_i_68_, v___x_75_);
v___x_77_ = lean_array_uset(v_bs_x27_73_, v_i_68_, v___x_74_);
v_i_68_ = v___x_76_;
v_bs_69_ = v___x_77_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6___boxed(lean_object* v_sz_79_, lean_object* v_i_80_, lean_object* v_bs_81_){
_start:
{
size_t v_sz_boxed_82_; size_t v_i_boxed_83_; lean_object* v_res_84_; 
v_sz_boxed_82_ = lean_unbox_usize(v_sz_79_);
lean_dec(v_sz_79_);
v_i_boxed_83_ = lean_unbox_usize(v_i_80_);
lean_dec(v_i_80_);
v_res_84_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(v_sz_boxed_82_, v_i_boxed_83_, v_bs_81_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(lean_object* v_x_85_, lean_object* v_x_86_, lean_object* v_x_87_, lean_object* v_x_88_){
_start:
{
lean_object* v_ks_89_; lean_object* v_vs_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_114_; 
v_ks_89_ = lean_ctor_get(v_x_85_, 0);
v_vs_90_ = lean_ctor_get(v_x_85_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_x_85_);
if (v_isSharedCheck_114_ == 0)
{
v___x_92_ = v_x_85_;
v_isShared_93_ = v_isSharedCheck_114_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_vs_90_);
lean_inc(v_ks_89_);
lean_dec(v_x_85_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_114_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_94_; uint8_t v___x_95_; 
v___x_94_ = lean_array_get_size(v_ks_89_);
v___x_95_ = lean_nat_dec_lt(v_x_86_, v___x_94_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
lean_dec(v_x_86_);
v___x_96_ = lean_array_push(v_ks_89_, v_x_87_);
v___x_97_ = lean_array_push(v_vs_90_, v_x_88_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 1, v___x_97_);
lean_ctor_set(v___x_92_, 0, v___x_96_);
v___x_99_ = v___x_92_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___x_97_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
else
{
lean_object* v_k_x27_101_; uint8_t v___x_102_; 
v_k_x27_101_ = lean_array_fget_borrowed(v_ks_89_, v_x_86_);
v___x_102_ = l_Lean_instBEqMVarId_beq(v_x_87_, v_k_x27_101_);
if (v___x_102_ == 0)
{
lean_object* v___x_104_; 
if (v_isShared_93_ == 0)
{
v___x_104_ = v___x_92_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_ks_89_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v_vs_90_);
v___x_104_ = v_reuseFailAlloc_108_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_add(v_x_86_, v___x_105_);
lean_dec(v_x_86_);
v_x_85_ = v___x_104_;
v_x_86_ = v___x_106_;
goto _start;
}
}
else
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_109_ = lean_array_fset(v_ks_89_, v_x_86_, v_x_87_);
v___x_110_ = lean_array_fset(v_vs_90_, v_x_86_, v_x_88_);
lean_dec(v_x_86_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 1, v___x_110_);
lean_ctor_set(v___x_92_, 0, v___x_109_);
v___x_112_ = v___x_92_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v___x_110_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
return v___x_112_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(lean_object* v_n_115_, lean_object* v_k_116_, lean_object* v_v_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(v_n_115_, v___x_118_, v_k_116_, v_v_117_);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(lean_object* v_x_121_, size_t v_x_122_, size_t v_x_123_, lean_object* v_x_124_, lean_object* v_x_125_){
_start:
{
if (lean_ptr_tag(v_x_121_) == 0)
{
lean_object* v_es_126_; size_t v___x_127_; size_t v___x_128_; lean_object* v_j_129_; lean_object* v___x_130_; uint8_t v___x_131_; 
v_es_126_ = lean_ctor_get(v_x_121_, 0);
v___x_127_ = ((size_t)31ULL);
v___x_128_ = lean_usize_land(v_x_122_, v___x_127_);
v_j_129_ = lean_usize_to_nat(v___x_128_);
v___x_130_ = lean_array_get_size(v_es_126_);
v___x_131_ = lean_nat_dec_lt(v_j_129_, v___x_130_);
if (v___x_131_ == 0)
{
lean_dec(v_j_129_);
lean_dec(v_x_125_);
lean_dec(v_x_124_);
return v_x_121_;
}
else
{
lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_171_; 
lean_inc_ref(v_es_126_);
v_isSharedCheck_171_ = !lean_is_exclusive(v_x_121_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; 
v_unused_172_ = lean_ctor_get(v_x_121_, 0);
lean_dec(v_unused_172_);
v___x_133_ = v_x_121_;
v_isShared_134_ = v_isSharedCheck_171_;
goto v_resetjp_132_;
}
else
{
lean_dec(v_x_121_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_171_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_xs_135_; lean_object* v_v_136_; lean_object* v___x_137_; lean_object* v_xs_x27_138_; lean_object* v___y_140_; 
v_xs_135_ = lean_ensure_exclusive_array(v_es_126_);
v_v_136_ = lean_array_fget_borrowed(v_xs_135_, v_j_129_);
v___x_137_ = lean_box(0);
v_xs_x27_138_ = lean_array_fset_exclusive_no_dec(v_xs_135_, v_j_129_, v___x_137_);
switch(lean_obj_tag(v_v_136_))
{
case 0:
{
lean_object* v_key_145_; lean_object* v_val_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_156_; 
v_key_145_ = lean_ctor_get(v_v_136_, 0);
v_val_146_ = lean_ctor_get(v_v_136_, 1);
v_isSharedCheck_156_ = !lean_is_exclusive(v_v_136_);
if (v_isSharedCheck_156_ == 0)
{
v___x_148_ = v_v_136_;
v_isShared_149_ = v_isSharedCheck_156_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_val_146_);
lean_inc(v_key_145_);
lean_dec(v_v_136_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_156_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
uint8_t v___x_150_; 
v___x_150_ = l_Lean_instBEqMVarId_beq(v_x_124_, v_key_145_);
if (v___x_150_ == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_del_object(v___x_148_);
v___x_151_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_145_, v_val_146_, v_x_124_, v_x_125_);
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v___x_151_);
v___y_140_ = v___x_152_;
goto v___jp_139_;
}
else
{
lean_object* v___x_154_; 
lean_dec(v_val_146_);
lean_dec(v_key_145_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 1, v_x_125_);
lean_ctor_set(v___x_148_, 0, v_x_124_);
v___x_154_ = v___x_148_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_x_124_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_x_125_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
v___y_140_ = v___x_154_;
goto v___jp_139_;
}
}
}
}
case 1:
{
lean_object* v_node_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_169_; 
v_node_157_ = lean_ctor_get(v_v_136_, 0);
v_isSharedCheck_169_ = !lean_is_exclusive(v_v_136_);
if (v_isSharedCheck_169_ == 0)
{
v___x_159_ = v_v_136_;
v_isShared_160_ = v_isSharedCheck_169_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_node_157_);
lean_dec(v_v_136_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_169_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
size_t v___x_161_; size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_161_ = ((size_t)5ULL);
v___x_162_ = lean_usize_shift_right(v_x_122_, v___x_161_);
v___x_163_ = ((size_t)1ULL);
v___x_164_ = lean_usize_add(v_x_123_, v___x_163_);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_node_157_, v___x_162_, v___x_164_, v_x_124_, v_x_125_);
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 0, v___x_165_);
v___x_167_ = v___x_159_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_165_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
v___y_140_ = v___x_167_;
goto v___jp_139_;
}
}
}
case 2:
{
lean_object* v___x_170_; 
v___x_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_170_, 0, v_x_124_);
lean_ctor_set(v___x_170_, 1, v_x_125_);
v___y_140_ = v___x_170_;
goto v___jp_139_;
}
default: LEAN_UNREACHABLE();
}
v___jp_139_:
{
lean_object* v___x_141_; lean_object* v___x_143_; 
v___x_141_ = lean_array_fset(v_xs_x27_138_, v_j_129_, v___y_140_);
lean_dec(v_j_129_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_141_);
v___x_143_ = v___x_133_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_141_);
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
else
{
lean_object* v_ks_173_; lean_object* v_vs_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_192_; 
v_ks_173_ = lean_ctor_get(v_x_121_, 0);
v_vs_174_ = lean_ctor_get(v_x_121_, 1);
v_isSharedCheck_192_ = !lean_is_exclusive(v_x_121_);
if (v_isSharedCheck_192_ == 0)
{
v___x_176_ = v_x_121_;
v_isShared_177_ = v_isSharedCheck_192_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_vs_174_);
lean_inc(v_ks_173_);
lean_dec(v_x_121_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_192_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_179_; 
if (v_isShared_177_ == 0)
{
v___x_179_ = v___x_176_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_ks_173_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_vs_174_);
v___x_179_ = v_reuseFailAlloc_191_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v_newNode_180_; size_t v___x_181_; uint8_t v___x_182_; 
v_newNode_180_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(v___x_179_, v_x_124_, v_x_125_);
v___x_181_ = ((size_t)7ULL);
v___x_182_ = lean_usize_dec_le(v___x_181_, v_x_123_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_183_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_180_);
v___x_184_ = lean_unsigned_to_nat(4u);
v___x_185_ = lean_nat_dec_lt(v___x_183_, v___x_184_);
lean_dec(v___x_183_);
if (v___x_185_ == 0)
{
lean_object* v_ks_186_; lean_object* v_vs_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_ks_186_ = lean_ctor_get(v_newNode_180_, 0);
lean_inc_ref(v_ks_186_);
v_vs_187_ = lean_ctor_get(v_newNode_180_, 1);
lean_inc_ref(v_vs_187_);
lean_dec_ref(v_newNode_180_);
v___x_188_ = lean_unsigned_to_nat(0u);
v___x_189_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_190_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_x_123_, v_ks_186_, v_vs_187_, v___x_188_, v___x_189_);
lean_dec_ref(v_vs_187_);
lean_dec_ref(v_ks_186_);
return v___x_190_;
}
else
{
return v_newNode_180_;
}
}
else
{
return v_newNode_180_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(size_t v_depth_193_, lean_object* v_keys_194_, lean_object* v_vals_195_, lean_object* v_i_196_, lean_object* v_entries_197_){
_start:
{
lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_198_ = lean_array_get_size(v_keys_194_);
v___x_199_ = lean_nat_dec_lt(v_i_196_, v___x_198_);
if (v___x_199_ == 0)
{
lean_dec(v_i_196_);
return v_entries_197_;
}
else
{
lean_object* v_k_200_; lean_object* v_v_201_; uint64_t v___x_202_; size_t v_h_203_; size_t v___x_204_; lean_object* v___x_205_; size_t v___x_206_; size_t v___x_207_; size_t v___x_208_; size_t v_h_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_k_200_ = lean_array_fget_borrowed(v_keys_194_, v_i_196_);
v_v_201_ = lean_array_fget_borrowed(v_vals_195_, v_i_196_);
v___x_202_ = l_Lean_instHashableMVarId_hash(v_k_200_);
v_h_203_ = lean_uint64_to_usize(v___x_202_);
v___x_204_ = ((size_t)5ULL);
v___x_205_ = lean_unsigned_to_nat(1u);
v___x_206_ = ((size_t)1ULL);
v___x_207_ = lean_usize_sub(v_depth_193_, v___x_206_);
v___x_208_ = lean_usize_mul(v___x_204_, v___x_207_);
v_h_209_ = lean_usize_shift_right(v_h_203_, v___x_208_);
v___x_210_ = lean_nat_add(v_i_196_, v___x_205_);
lean_dec(v_i_196_);
lean_inc(v_v_201_);
lean_inc(v_k_200_);
v___x_211_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_entries_197_, v_h_209_, v_depth_193_, v_k_200_, v_v_201_);
v_i_196_ = v___x_210_;
v_entries_197_ = v___x_211_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg___boxed(lean_object* v_depth_213_, lean_object* v_keys_214_, lean_object* v_vals_215_, lean_object* v_i_216_, lean_object* v_entries_217_){
_start:
{
size_t v_depth_boxed_218_; lean_object* v_res_219_; 
v_depth_boxed_218_ = lean_unbox_usize(v_depth_213_);
lean_dec(v_depth_213_);
v_res_219_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_depth_boxed_218_, v_keys_214_, v_vals_215_, v_i_216_, v_entries_217_);
lean_dec_ref(v_vals_215_);
lean_dec_ref(v_keys_214_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_x_220_, lean_object* v_x_221_, lean_object* v_x_222_, lean_object* v_x_223_, lean_object* v_x_224_){
_start:
{
size_t v_x_11216__boxed_225_; size_t v_x_11217__boxed_226_; lean_object* v_res_227_; 
v_x_11216__boxed_225_ = lean_unbox_usize(v_x_221_);
lean_dec(v_x_221_);
v_x_11217__boxed_226_ = lean_unbox_usize(v_x_222_);
lean_dec(v_x_222_);
v_res_227_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_220_, v_x_11216__boxed_225_, v_x_11217__boxed_226_, v_x_223_, v_x_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(lean_object* v_x_228_, lean_object* v_x_229_, lean_object* v_x_230_){
_start:
{
uint64_t v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v___x_234_; 
v___x_231_ = l_Lean_instHashableMVarId_hash(v_x_229_);
v___x_232_ = lean_uint64_to_usize(v___x_231_);
v___x_233_ = ((size_t)1ULL);
v___x_234_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_228_, v___x_232_, v___x_233_, v_x_229_, v_x_230_);
return v___x_234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(lean_object* v_mvarId_235_, lean_object* v_fvars_236_, lean_object* v_mvarIdPending_237_, lean_object* v___y_238_){
_start:
{
lean_object* v___x_240_; lean_object* v_mctx_241_; lean_object* v_cache_242_; lean_object* v_zetaDeltaFVarIds_243_; lean_object* v_postponed_244_; lean_object* v_diag_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_275_; 
v___x_240_ = lean_st_ref_take(v___y_238_);
v_mctx_241_ = lean_ctor_get(v___x_240_, 0);
v_cache_242_ = lean_ctor_get(v___x_240_, 1);
v_zetaDeltaFVarIds_243_ = lean_ctor_get(v___x_240_, 2);
v_postponed_244_ = lean_ctor_get(v___x_240_, 3);
v_diag_245_ = lean_ctor_get(v___x_240_, 4);
v_isSharedCheck_275_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_275_ == 0)
{
v___x_247_ = v___x_240_;
v_isShared_248_ = v_isSharedCheck_275_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_diag_245_);
lean_inc(v_postponed_244_);
lean_inc(v_zetaDeltaFVarIds_243_);
lean_inc(v_cache_242_);
lean_inc(v_mctx_241_);
lean_dec(v___x_240_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_275_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v_depth_249_; lean_object* v_levelAssignDepth_250_; lean_object* v_lmvarCounter_251_; lean_object* v_mvarCounter_252_; lean_object* v_lDecls_253_; lean_object* v_decls_254_; lean_object* v_userNames_255_; lean_object* v_lAssignment_256_; lean_object* v_eAssignment_257_; lean_object* v_dAssignment_258_; lean_object* v_instanceTypedMVars_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_274_; 
v_depth_249_ = lean_ctor_get(v_mctx_241_, 0);
v_levelAssignDepth_250_ = lean_ctor_get(v_mctx_241_, 1);
v_lmvarCounter_251_ = lean_ctor_get(v_mctx_241_, 2);
v_mvarCounter_252_ = lean_ctor_get(v_mctx_241_, 3);
v_lDecls_253_ = lean_ctor_get(v_mctx_241_, 4);
v_decls_254_ = lean_ctor_get(v_mctx_241_, 5);
v_userNames_255_ = lean_ctor_get(v_mctx_241_, 6);
v_lAssignment_256_ = lean_ctor_get(v_mctx_241_, 7);
v_eAssignment_257_ = lean_ctor_get(v_mctx_241_, 8);
v_dAssignment_258_ = lean_ctor_get(v_mctx_241_, 9);
v_instanceTypedMVars_259_ = lean_ctor_get(v_mctx_241_, 10);
v_isSharedCheck_274_ = !lean_is_exclusive(v_mctx_241_);
if (v_isSharedCheck_274_ == 0)
{
v___x_261_ = v_mctx_241_;
v_isShared_262_ = v_isSharedCheck_274_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_instanceTypedMVars_259_);
lean_inc(v_dAssignment_258_);
lean_inc(v_eAssignment_257_);
lean_inc(v_lAssignment_256_);
lean_inc(v_userNames_255_);
lean_inc(v_decls_254_);
lean_inc(v_lDecls_253_);
lean_inc(v_mvarCounter_252_);
lean_inc(v_lmvarCounter_251_);
lean_inc(v_levelAssignDepth_250_);
lean_inc(v_depth_249_);
lean_dec(v_mctx_241_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_274_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_263_ = lean_box(0);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v_fvars_236_);
lean_ctor_set(v___x_264_, 1, v_mvarIdPending_237_);
v___x_265_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_dAssignment_258_, v_mvarId_235_, v___x_264_);
if (v_isShared_262_ == 0)
{
lean_ctor_set(v___x_261_, 9, v___x_265_);
v___x_267_ = v___x_261_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_depth_249_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_levelAssignDepth_250_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v_lmvarCounter_251_);
lean_ctor_set(v_reuseFailAlloc_273_, 3, v_mvarCounter_252_);
lean_ctor_set(v_reuseFailAlloc_273_, 4, v_lDecls_253_);
lean_ctor_set(v_reuseFailAlloc_273_, 5, v_decls_254_);
lean_ctor_set(v_reuseFailAlloc_273_, 6, v_userNames_255_);
lean_ctor_set(v_reuseFailAlloc_273_, 7, v_lAssignment_256_);
lean_ctor_set(v_reuseFailAlloc_273_, 8, v_eAssignment_257_);
lean_ctor_set(v_reuseFailAlloc_273_, 9, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_273_, 10, v_instanceTypedMVars_259_);
v___x_267_ = v_reuseFailAlloc_273_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_269_; 
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 0, v___x_267_);
v___x_269_ = v___x_247_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_cache_242_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_zetaDeltaFVarIds_243_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_postponed_244_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_diag_245_);
v___x_269_ = v_reuseFailAlloc_272_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; uint8_t v_tag_271_; 
v___x_270_ = lean_st_ref_put(v___y_238_, v___x_269_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_271_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg___boxed(lean_object* v_mvarId_276_, lean_object* v_fvars_277_, lean_object* v_mvarIdPending_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
lean_object* v_res_281_; 
{
struct lean_results_1 _res = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v_mvarId_276_, v_fvars_277_, v_mvarIdPending_278_, v___y_279_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v___y_279_);
return v_res_281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(lean_object* v_mvarId_282_, lean_object* v_val_283_, lean_object* v___y_284_){
_start:
{
lean_object* v___x_286_; lean_object* v_mctx_287_; lean_object* v_cache_288_; lean_object* v_zetaDeltaFVarIds_289_; lean_object* v_postponed_290_; lean_object* v_diag_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_320_; 
v___x_286_ = lean_st_ref_take(v___y_284_);
v_mctx_287_ = lean_ctor_get(v___x_286_, 0);
v_cache_288_ = lean_ctor_get(v___x_286_, 1);
v_zetaDeltaFVarIds_289_ = lean_ctor_get(v___x_286_, 2);
v_postponed_290_ = lean_ctor_get(v___x_286_, 3);
v_diag_291_ = lean_ctor_get(v___x_286_, 4);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_320_ == 0)
{
v___x_293_ = v___x_286_;
v_isShared_294_ = v_isSharedCheck_320_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_diag_291_);
lean_inc(v_postponed_290_);
lean_inc(v_zetaDeltaFVarIds_289_);
lean_inc(v_cache_288_);
lean_inc(v_mctx_287_);
lean_dec(v___x_286_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_320_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v_depth_295_; lean_object* v_levelAssignDepth_296_; lean_object* v_lmvarCounter_297_; lean_object* v_mvarCounter_298_; lean_object* v_lDecls_299_; lean_object* v_decls_300_; lean_object* v_userNames_301_; lean_object* v_lAssignment_302_; lean_object* v_eAssignment_303_; lean_object* v_dAssignment_304_; lean_object* v_instanceTypedMVars_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_319_; 
v_depth_295_ = lean_ctor_get(v_mctx_287_, 0);
v_levelAssignDepth_296_ = lean_ctor_get(v_mctx_287_, 1);
v_lmvarCounter_297_ = lean_ctor_get(v_mctx_287_, 2);
v_mvarCounter_298_ = lean_ctor_get(v_mctx_287_, 3);
v_lDecls_299_ = lean_ctor_get(v_mctx_287_, 4);
v_decls_300_ = lean_ctor_get(v_mctx_287_, 5);
v_userNames_301_ = lean_ctor_get(v_mctx_287_, 6);
v_lAssignment_302_ = lean_ctor_get(v_mctx_287_, 7);
v_eAssignment_303_ = lean_ctor_get(v_mctx_287_, 8);
v_dAssignment_304_ = lean_ctor_get(v_mctx_287_, 9);
v_instanceTypedMVars_305_ = lean_ctor_get(v_mctx_287_, 10);
v_isSharedCheck_319_ = !lean_is_exclusive(v_mctx_287_);
if (v_isSharedCheck_319_ == 0)
{
v___x_307_ = v_mctx_287_;
v_isShared_308_ = v_isSharedCheck_319_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_instanceTypedMVars_305_);
lean_inc(v_dAssignment_304_);
lean_inc(v_eAssignment_303_);
lean_inc(v_lAssignment_302_);
lean_inc(v_userNames_301_);
lean_inc(v_decls_300_);
lean_inc(v_lDecls_299_);
lean_inc(v_mvarCounter_298_);
lean_inc(v_lmvarCounter_297_);
lean_inc(v_levelAssignDepth_296_);
lean_inc(v_depth_295_);
lean_dec(v_mctx_287_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_319_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_309_ = lean_box(0);
v___x_310_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_eAssignment_303_, v_mvarId_282_, v_val_283_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 8, v___x_310_);
v___x_312_ = v___x_307_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_depth_295_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v_levelAssignDepth_296_);
lean_ctor_set(v_reuseFailAlloc_318_, 2, v_lmvarCounter_297_);
lean_ctor_set(v_reuseFailAlloc_318_, 3, v_mvarCounter_298_);
lean_ctor_set(v_reuseFailAlloc_318_, 4, v_lDecls_299_);
lean_ctor_set(v_reuseFailAlloc_318_, 5, v_decls_300_);
lean_ctor_set(v_reuseFailAlloc_318_, 6, v_userNames_301_);
lean_ctor_set(v_reuseFailAlloc_318_, 7, v_lAssignment_302_);
lean_ctor_set(v_reuseFailAlloc_318_, 8, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_318_, 9, v_dAssignment_304_);
lean_ctor_set(v_reuseFailAlloc_318_, 10, v_instanceTypedMVars_305_);
v___x_312_ = v_reuseFailAlloc_318_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 0, v___x_312_);
v___x_314_ = v___x_293_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_312_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_cache_288_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_zetaDeltaFVarIds_289_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v_postponed_290_);
lean_ctor_set(v_reuseFailAlloc_317_, 4, v_diag_291_);
v___x_314_ = v_reuseFailAlloc_317_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; uint8_t v_tag_316_; 
v___x_315_ = lean_st_ref_put(v___y_284_, v___x_314_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_316_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg___boxed(lean_object* v_mvarId_321_, lean_object* v_val_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_321_, v_val_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(lean_object* v___x_326_, lean_object* v_userName_327_, lean_object* v_lctx_328_, lean_object* v_localInstances_329_, lean_object* v_type_330_, lean_object* v_max_331_, lean_object* v_mvarId_332_, lean_object* v_lctx_333_, lean_object* v_localInsts_334_, lean_object* v_fvars_335_, lean_object* v_type_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_array_get_size(v_fvars_335_);
v___x_345_ = lean_nat_dec_eq(v___x_344_, v___x_326_);
if (v___x_345_ == 0)
{
lean_object* v___y_346_; uint8_t v___y_347_; 
lean_inc_ref(v_fvars_335_);
lean_inc(v___x_326_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_336_, v___x_326_, v___x_344_, v_fvars_335_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
uint8_t v___x_348_; lean_object* v___y_349_; uint8_t v___y_350_; 
v___x_348_ = 2;
lean_inc(v___x_326_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_333_, v_localInsts_334_, v___y_346_, v___x_348_, v_userName_327_, v___x_326_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_349_ = _res.v0;
v___y_350_ = _res.v1;
}
if (v___y_350_ == 0)
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
v___x_351_ = l_Lean_Expr_mvarId_x21(v___y_349_);
lean_dec(v___y_349_);
v___x_352_ = lean_box(0);
lean_inc(v___x_326_);
lean_inc_ref(v_type_330_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_328_, v_localInstances_329_, v_type_330_, v___x_348_, v___x_352_, v___x_326_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___y_358_; uint8_t v___y_359_; 
lean_inc(v___y_353_);
v___x_355_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkAppBVars(v___y_353_, v___x_344_);
v___x_356_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(v_max_331_, v___x_326_, v_type_330_, v___x_355_);
lean_dec_ref(v___x_355_);
lean_dec(v___x_326_);
v___x_357_ = l_Lean_Expr_mvarId_x21(v___y_353_);
lean_dec(v___y_353_);
lean_inc(v___x_351_);
lean_inc_ref(v_fvars_335_);
{
struct lean_results_1 _res = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v___x_357_, v_fvars_335_, v___x_351_, v___y_340_);
v___y_358_ = _res.v0;
v___y_359_ = _res.v1;
}
if (v___y_359_ == 0)
{
lean_object* v___y_360_; uint8_t v___y_361_; 
lean_dec(v___y_358_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_332_, v___x_356_, v___y_340_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v___x_362_; uint8_t v_tag_363_; 
lean_dec(v___y_360_);
v___x_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_362_, 0, v_fvars_335_);
lean_ctor_set(v___x_362_, 1, v___x_351_);
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
else
{
uint8_t v_tag_364_; 
lean_dec(v___x_351_);
lean_dec_ref(v_fvars_335_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_365_; 
lean_dec_ref(v___x_356_);
lean_dec(v___x_351_);
lean_dec_ref(v_fvars_335_);
lean_dec(v_mvarId_332_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_358_, v_tag_365_};
return _res;
}
}
else
{
uint8_t v_tag_366_; 
lean_dec(v___x_351_);
lean_dec_ref(v_fvars_335_);
lean_dec(v_mvarId_332_);
lean_dec_ref(v_type_330_);
lean_dec(v___x_326_);
v_tag_366_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_366_};
return _res;
}
}
else
{
uint8_t v_tag_367_; 
lean_dec_ref(v_fvars_335_);
lean_dec(v_mvarId_332_);
lean_dec_ref(v_type_330_);
lean_dec_ref(v_localInstances_329_);
lean_dec_ref(v_lctx_328_);
lean_dec(v___x_326_);
v_tag_367_ = 1;
struct lean_results_1 _res = {v___y_349_, v_tag_367_};
return _res;
}
}
else
{
uint8_t v_tag_368_; 
lean_dec_ref(v_fvars_335_);
lean_dec_ref(v_localInsts_334_);
lean_dec_ref(v_lctx_333_);
lean_dec(v_mvarId_332_);
lean_dec_ref(v_type_330_);
lean_dec_ref(v_localInstances_329_);
lean_dec_ref(v_lctx_328_);
lean_dec(v_userName_327_);
lean_dec(v___x_326_);
v_tag_368_ = 1;
struct lean_results_1 _res = {v___y_346_, v_tag_368_};
return _res;
}
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v_tag_371_; 
lean_dec_ref(v_type_336_);
lean_dec_ref(v_fvars_335_);
lean_dec_ref(v_localInsts_334_);
lean_dec_ref(v_lctx_333_);
lean_dec_ref(v_type_330_);
lean_dec_ref(v_localInstances_329_);
lean_dec_ref(v_lctx_328_);
lean_dec(v_userName_327_);
v___x_369_ = lean_mk_empty_array_with_capacity(v___x_326_);
lean_dec(v___x_326_);
v___x_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_mvarId_332_);
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed(lean_object** _args){
lean_object* v___x_372_ = _args[0];
lean_object* v_userName_373_ = _args[1];
lean_object* v_lctx_374_ = _args[2];
lean_object* v_localInstances_375_ = _args[3];
lean_object* v_type_376_ = _args[4];
lean_object* v_max_377_ = _args[5];
lean_object* v_mvarId_378_ = _args[6];
lean_object* v_lctx_379_ = _args[7];
lean_object* v_localInsts_380_ = _args[8];
lean_object* v_fvars_381_ = _args[9];
lean_object* v_type_382_ = _args[10];
lean_object* v___y_383_ = _args[11];
lean_object* v___y_384_ = _args[12];
lean_object* v___y_385_ = _args[13];
lean_object* v___y_386_ = _args[14];
lean_object* v___y_387_ = _args[15];
lean_object* v___y_388_ = _args[16];
lean_object* v___y_389_ = _args[17];
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(v___x_372_, v_userName_373_, v_lctx_374_, v_localInstances_375_, v_type_376_, v_max_377_, v_mvarId_378_, v_lctx_379_, v_localInsts_380_, v_fvars_381_, v_type_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
lean_dec_ref(v___y_385_);
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v_max_377_);
return v_res_390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(lean_object* v_localInsts_391_, lean_object* v_fvar_392_, lean_object* v_type_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
lean_object* v___y_399_; uint8_t v___y_400_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isClass_x3f(v_type_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
if (lean_obj_tag(v___y_399_) == 1)
{
lean_object* v_val_401_; lean_object* v___x_402_; lean_object* v___x_403_; uint8_t v_tag_404_; 
v_val_401_ = lean_ctor_get(v___y_399_, 0);
lean_inc(v_val_401_);
lean_dec_ref_known(v___y_399_, 1);
v___x_402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_402_, 0, v_val_401_);
lean_ctor_set(v___x_402_, 1, v_fvar_392_);
v___x_403_ = lean_array_push(v_localInsts_391_, v___x_402_);
v_tag_404_ = 0;
struct lean_results_1 _res = {v___x_403_, v_tag_404_};
return _res;
}
else
{
uint8_t v_tag_405_; 
lean_dec(v___y_399_);
lean_dec_ref(v_fvar_392_);
v_tag_405_ = 0;
struct lean_results_1 _res = {v_localInsts_391_, v_tag_405_};
return _res;
}
}
else
{
uint8_t v_tag_406_; 
lean_dec_ref(v_fvar_392_);
lean_dec_ref(v_localInsts_391_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_399_, v_tag_406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed(lean_object* v_localInsts_407_, lean_object* v_fvar_408_, lean_object* v_type_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(v_localInsts_407_, v_fvar_408_, v_type_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
return v_res_415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(lean_object* v_names_416_, uint8_t v_hygienic_417_, lean_object* v_lctx_418_, lean_object* v_binderName_419_, lean_object* v_i_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_426_ = lean_array_get_size(v_names_416_);
v___x_427_ = lean_nat_dec_lt(v_i_420_, v___x_426_);
if (v___x_427_ == 0)
{
return l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_418_, v_binderName_419_, v_hygienic_417_, v___y_423_, v___y_424_);
}
else
{
lean_object* v___x_430_; uint8_t v_tag_431_; 
lean_dec(v_binderName_419_);
v___x_430_ = lean_array_fget_borrowed(v_names_416_, v_i_420_);
v_tag_431_ = 0;
lean_inc(v___x_430_);
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed(lean_object* v_names_432_, lean_object* v_hygienic_433_, lean_object* v_lctx_434_, lean_object* v_binderName_435_, lean_object* v_i_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
uint8_t v_hygienic_boxed_442_; lean_object* v_res_443_; 
v_hygienic_boxed_442_ = lean_unbox(v_hygienic_433_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(v_names_432_, v_hygienic_boxed_442_, v_lctx_434_, v_binderName_435_, v_i_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
lean_dec(v___y_438_);
lean_dec_ref(v___y_437_);
lean_dec(v_i_436_);
lean_dec_ref(v_lctx_434_);
lean_dec_ref(v_names_432_);
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(lean_object* v___y_444_){
_start:
{
lean_object* v___x_446_; lean_object* v_ngen_447_; lean_object* v_namePrefix_448_; lean_object* v_idx_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_479_; 
v___x_446_ = lean_st_ref_get(v___y_444_);
v_ngen_447_ = lean_ctor_get(v___x_446_, 2);
lean_inc_ref(v_ngen_447_);
lean_dec(v___x_446_);
v_namePrefix_448_ = lean_ctor_get(v_ngen_447_, 0);
v_idx_449_ = lean_ctor_get(v_ngen_447_, 1);
v_isSharedCheck_479_ = !lean_is_exclusive(v_ngen_447_);
if (v_isSharedCheck_479_ == 0)
{
v___x_451_ = v_ngen_447_;
v_isShared_452_ = v_isSharedCheck_479_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_idx_449_);
lean_inc(v_namePrefix_448_);
lean_dec(v_ngen_447_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_479_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v_r_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
lean_inc(v_idx_449_);
lean_inc(v_namePrefix_448_);
v_r_453_ = l_Lean_Name_num___override(v_namePrefix_448_, v_idx_449_);
v___x_454_ = lean_unsigned_to_nat(1u);
v___x_455_ = lean_nat_add(v_idx_449_, v___x_454_);
lean_dec(v_idx_449_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 1, v___x_455_);
v___x_457_ = v___x_451_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_namePrefix_448_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v___x_455_);
v___x_457_ = v_reuseFailAlloc_478_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; lean_object* v_env_459_; lean_object* v_nextMacroScope_460_; lean_object* v_auxDeclNGen_461_; lean_object* v_traceState_462_; lean_object* v_cache_463_; lean_object* v_recordedDeps_464_; lean_object* v_messages_465_; lean_object* v_infoState_466_; lean_object* v_snapshotTasks_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_476_; 
v___x_458_ = lean_st_ref_take(v___y_444_);
v_env_459_ = lean_ctor_get(v___x_458_, 0);
v_nextMacroScope_460_ = lean_ctor_get(v___x_458_, 1);
v_auxDeclNGen_461_ = lean_ctor_get(v___x_458_, 3);
v_traceState_462_ = lean_ctor_get(v___x_458_, 4);
v_cache_463_ = lean_ctor_get(v___x_458_, 5);
v_recordedDeps_464_ = lean_ctor_get(v___x_458_, 6);
v_messages_465_ = lean_ctor_get(v___x_458_, 7);
v_infoState_466_ = lean_ctor_get(v___x_458_, 8);
v_snapshotTasks_467_ = lean_ctor_get(v___x_458_, 9);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v___x_458_, 2);
lean_dec(v_unused_477_);
v___x_469_ = v___x_458_;
v_isShared_470_ = v_isSharedCheck_476_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_snapshotTasks_467_);
lean_inc(v_infoState_466_);
lean_inc(v_messages_465_);
lean_inc(v_recordedDeps_464_);
lean_inc(v_cache_463_);
lean_inc(v_traceState_462_);
lean_inc(v_auxDeclNGen_461_);
lean_inc(v_nextMacroScope_460_);
lean_inc(v_env_459_);
lean_dec(v___x_458_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_476_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_472_; 
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 2, v___x_457_);
v___x_472_ = v___x_469_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_env_459_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_nextMacroScope_460_);
lean_ctor_set(v_reuseFailAlloc_475_, 2, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_475_, 3, v_auxDeclNGen_461_);
lean_ctor_set(v_reuseFailAlloc_475_, 4, v_traceState_462_);
lean_ctor_set(v_reuseFailAlloc_475_, 5, v_cache_463_);
lean_ctor_set(v_reuseFailAlloc_475_, 6, v_recordedDeps_464_);
lean_ctor_set(v_reuseFailAlloc_475_, 7, v_messages_465_);
lean_ctor_set(v_reuseFailAlloc_475_, 8, v_infoState_466_);
lean_ctor_set(v_reuseFailAlloc_475_, 9, v_snapshotTasks_467_);
v___x_472_ = v_reuseFailAlloc_475_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_473_; uint8_t v_tag_474_; 
v___x_473_ = lean_st_ref_put(v___y_444_, v___x_472_);
v_tag_474_ = 0;
struct lean_results_1 _res = {v_r_453_, v_tag_474_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg___boxed(lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v_res_482_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_480_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v___y_480_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v___y_490_; uint8_t v___y_491_; uint8_t v_tag_492_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_488_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
v_tag_492_ = 0;
struct lean_results_1 _res = {v___y_490_, v_tag_492_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1___boxed(lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(size_t v_sz_501_, size_t v_i_502_, lean_object* v_bs_503_){
_start:
{
uint8_t v___x_504_; 
v___x_504_ = lean_usize_dec_lt(v_i_502_, v_sz_501_);
if (v___x_504_ == 0)
{
return v_bs_503_;
}
else
{
lean_object* v_v_505_; lean_object* v___x_506_; lean_object* v_bs_x27_507_; lean_object* v___x_508_; size_t v___x_509_; size_t v___x_510_; lean_object* v___x_511_; 
v_v_505_ = lean_array_uget(v_bs_503_, v_i_502_);
v___x_506_ = lean_unsigned_to_nat(0u);
v_bs_x27_507_ = lean_array_uset(v_bs_503_, v_i_502_, v___x_506_);
v___x_508_ = l_Lean_mkFVar(v_v_505_);
v___x_509_ = ((size_t)1ULL);
v___x_510_ = lean_usize_add(v_i_502_, v___x_509_);
v___x_511_ = lean_array_uset(v_bs_x27_507_, v_i_502_, v___x_508_);
v_i_502_ = v___x_510_;
v_bs_503_ = v___x_511_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0___boxed(lean_object* v_sz_513_, lean_object* v_i_514_, lean_object* v_bs_515_){
_start:
{
size_t v_sz_boxed_516_; size_t v_i_boxed_517_; lean_object* v_res_518_; 
v_sz_boxed_516_ = lean_unbox_usize(v_sz_513_);
lean_dec(v_sz_513_);
v_i_boxed_517_ = lean_unbox_usize(v_i_514_);
lean_dec(v_i_514_);
v_res_518_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(v_sz_boxed_516_, v_i_boxed_517_, v_bs_515_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(lean_object* v_mvarId_524_, lean_object* v_max_525_, lean_object* v_names_526_, uint8_t v_hygienic_527_, lean_object* v_finalize_528_, lean_object* v_mkName_529_, lean_object* v_updateLocalInsts_530_, lean_object* v_i_531_, lean_object* v_lctx_532_, lean_object* v_localInsts_533_, lean_object* v_fvars_534_, lean_object* v_type_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_mvarId_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; uint8_t v___x_571_; 
v___x_571_ = lean_nat_dec_le(v_max_525_, v_i_531_);
if (v___x_571_ == 0)
{
switch(lean_ptr_tag(v_type_535_))
{
case 10:
{
lean_object* v_expr_572_; 
v_expr_572_ = lean_ctor_get(v_type_535_, 1);
lean_inc_ref(v_expr_572_);
lean_dec_ref_known(v_type_535_, 2);
v_type_535_ = v_expr_572_;
goto _start;
}
case 7:
{
lean_object* v_binderName_575_; lean_object* v_binderType_576_; lean_object* v_body_577_; uint8_t v_binderInfo_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v_binderName_575_ = lean_ctor_get(v_type_535_, 0);
lean_inc(v_binderName_575_);
v_binderType_576_ = lean_ctor_get(v_type_535_, 1);
lean_inc_ref(v_binderType_576_);
v_body_577_ = lean_ctor_get(v_type_535_, 2);
lean_inc_ref(v_body_577_);
v_binderInfo_578_ = lean_ctor_get_uint8(v_type_535_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_535_, 3);
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = lean_array_get_size(v_fvars_534_);
lean_inc_ref(v_fvars_534_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_binderType_576_, v___x_579_, v___x_580_, v_fvars_534_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
lean_object* v___y_583_; uint8_t v___y_584_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v___x_585_; 
lean_inc_ref(v_mkName_529_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_i_531_);
lean_inc_ref(v_lctx_532_);
v___x_585_ = lean_apply_8(v_mkName_529_, v_lctx_532_, v_binderName_575_, v_i_531_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
if (lean_ptr_tag(v___x_585_) == 0)
{
lean_object* v_a_586_; uint8_t v___x_587_; lean_object* v___x_588_; lean_object* v___y_589_; uint8_t v___y_590_; 
v_a_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_a_586_);
lean_dec_ref_known(v___x_585_, 1);
v___x_587_ = l_Lean_LocalDeclKind_ofBinderName(v_a_586_);
lean_inc(v___y_581_);
lean_inc(v___y_583_);
v___x_588_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_532_, v___y_583_, v_a_586_, v___y_581_, v_binderInfo_578_, v___x_587_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v___y_583_, v_a_537_);
v___y_589_ = _res.v0;
v___y_590_ = _res.v1;
}
if (v___y_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
lean_inc(v___y_589_);
v___x_591_ = lean_array_push(v_fvars_534_, v___y_589_);
lean_inc_ref(v_updateLocalInsts_530_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
v___x_592_ = lean_apply_8(v_updateLocalInsts_530_, v_localInsts_533_, v___y_589_, v___y_581_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
if (lean_ptr_tag(v___x_592_) == 0)
{
lean_object* v_a_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v_a_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_593_);
lean_dec_ref_known(v___x_592_, 1);
v___x_594_ = lean_unsigned_to_nat(1u);
v___x_595_ = lean_nat_add(v_i_531_, v___x_594_);
lean_dec(v_i_531_);
v_i_531_ = v___x_595_;
v_lctx_532_ = v___x_588_;
v_localInsts_533_ = v_a_593_;
v_fvars_534_ = v___x_591_;
v_type_535_ = v_body_577_;
goto _start;
}
else
{
lean_object* v_a_598_; uint8_t v_tag_599_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v___x_588_);
lean_dec_ref(v_body_577_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_a_598_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_598_);
lean_dec_ref_known(v___x_592_, 1);
v_tag_599_ = 1;
struct lean_results_1 _res = {v_a_598_, v_tag_599_};
return _res;
}
}
else
{
uint8_t v_tag_600_; 
lean_dec_ref(v___x_588_);
lean_dec(v___y_581_);
lean_dec_ref(v_body_577_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_600_ = 1;
struct lean_results_1 _res = {v___y_589_, v_tag_600_};
return _res;
}
}
else
{
lean_object* v_a_601_; uint8_t v_tag_602_; 
lean_dec(v___y_583_);
lean_dec(v___y_581_);
lean_dec_ref(v_body_577_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_a_601_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_a_601_);
lean_dec_ref_known(v___x_585_, 1);
v_tag_602_ = 1;
struct lean_results_1 _res = {v_a_601_, v_tag_602_};
return _res;
}
}
else
{
uint8_t v_tag_603_; 
lean_dec(v___y_581_);
lean_dec_ref(v_body_577_);
lean_dec(v_binderName_575_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_603_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_603_};
return _res;
}
}
else
{
uint8_t v_tag_604_; 
lean_dec_ref(v_body_577_);
lean_dec(v_binderName_575_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_604_ = 1;
struct lean_results_1 _res = {v___y_581_, v_tag_604_};
return _res;
}
}
case 8:
{
lean_object* v_declName_605_; lean_object* v_type_606_; lean_object* v_value_607_; lean_object* v_body_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___y_611_; uint8_t v___y_612_; 
v_declName_605_ = lean_ctor_get(v_type_535_, 0);
lean_inc(v_declName_605_);
v_type_606_ = lean_ctor_get(v_type_535_, 1);
lean_inc_ref(v_type_606_);
v_value_607_ = lean_ctor_get(v_type_535_, 2);
lean_inc_ref(v_value_607_);
v_body_608_ = lean_ctor_get(v_type_535_, 3);
lean_inc_ref(v_body_608_);
lean_dec_ref_known(v_type_535_, 4);
v___x_609_ = lean_unsigned_to_nat(0u);
v___x_610_ = lean_array_get_size(v_fvars_534_);
lean_inc_ref(v_fvars_534_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_606_, v___x_609_, v___x_610_, v_fvars_534_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
lean_object* v___y_613_; uint8_t v___y_614_; 
lean_inc_ref(v_fvars_534_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_value_607_, v___x_609_, v___x_610_, v_fvars_534_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v___y_615_; uint8_t v___y_616_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
lean_object* v___x_617_; 
lean_inc_ref(v_mkName_529_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_i_531_);
lean_inc_ref(v_lctx_532_);
v___x_617_ = lean_apply_8(v_mkName_529_, v_lctx_532_, v_declName_605_, v_i_531_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
if (lean_ptr_tag(v___x_617_) == 0)
{
lean_object* v_a_618_; uint8_t v___x_619_; lean_object* v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v_a_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_a_618_);
lean_dec_ref_known(v___x_617_, 1);
v___x_619_ = l_Lean_LocalDeclKind_ofBinderName(v_a_618_);
lean_inc(v___y_611_);
lean_inc(v___y_615_);
v___x_620_ = l_Lean_LocalContext_mkLetDecl(v_lctx_532_, v___y_615_, v_a_618_, v___y_611_, v___y_613_, v___x_571_, v___x_619_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v___y_615_, v_a_537_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; 
lean_inc(v___y_621_);
v___x_623_ = lean_array_push(v_fvars_534_, v___y_621_);
lean_inc_ref(v_updateLocalInsts_530_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
v___x_624_ = lean_apply_8(v_updateLocalInsts_530_, v_localInsts_533_, v___y_621_, v___y_611_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
if (lean_ptr_tag(v___x_624_) == 0)
{
lean_object* v_a_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v_a_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___x_624_, 1);
v___x_626_ = lean_unsigned_to_nat(1u);
v___x_627_ = lean_nat_add(v_i_531_, v___x_626_);
lean_dec(v_i_531_);
v_i_531_ = v___x_627_;
v_lctx_532_ = v___x_620_;
v_localInsts_533_ = v_a_625_;
v_fvars_534_ = v___x_623_;
v_type_535_ = v_body_608_;
goto _start;
}
else
{
lean_object* v_a_630_; uint8_t v_tag_631_; 
lean_dec_ref(v___x_623_);
lean_dec_ref(v___x_620_);
lean_dec_ref(v_body_608_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_a_630_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_630_);
lean_dec_ref_known(v___x_624_, 1);
v_tag_631_ = 1;
struct lean_results_1 _res = {v_a_630_, v_tag_631_};
return _res;
}
}
else
{
uint8_t v_tag_632_; 
lean_dec_ref(v___x_620_);
lean_dec(v___y_611_);
lean_dec_ref(v_body_608_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_632_};
return _res;
}
}
else
{
lean_object* v_a_633_; uint8_t v_tag_634_; 
lean_dec(v___y_615_);
lean_dec(v___y_613_);
lean_dec(v___y_611_);
lean_dec_ref(v_body_608_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_a_633_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_617_, 1);
v_tag_634_ = 1;
struct lean_results_1 _res = {v_a_633_, v_tag_634_};
return _res;
}
}
else
{
uint8_t v_tag_635_; 
lean_dec(v___y_613_);
lean_dec(v___y_611_);
lean_dec_ref(v_body_608_);
lean_dec(v_declName_605_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_635_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_635_};
return _res;
}
}
else
{
uint8_t v_tag_636_; 
lean_dec(v___y_611_);
lean_dec_ref(v_body_608_);
lean_dec(v_declName_605_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_636_};
return _res;
}
}
else
{
uint8_t v_tag_637_; 
lean_dec_ref(v_body_608_);
lean_dec_ref(v_value_607_);
lean_dec(v_declName_605_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_611_, v_tag_637_};
return _res;
}
}
default: 
{
lean_object* v___x_638_; uint8_t v___x_639_; 
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
v___x_638_ = l_Lean_Expr_getAppFn(v_type_535_);
v___x_639_ = l_Lean_Expr_isMVar(v___x_638_);
lean_dec_ref(v___x_638_);
if (v___x_639_ == 0)
{
lean_object* v___x_640_; 
lean_dec(v_i_531_);
lean_dec(v_mvarId_524_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_a_537_);
lean_inc_ref(v_a_536_);
v___x_640_ = lean_apply_11(v_finalize_528_, v_lctx_532_, v_localInsts_533_, v_fvars_534_, v_type_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_640_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_640_);
lean_dec_ref(v___x_640_);
return _res;
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___y_643_; uint8_t v___y_644_; 
v___x_641_ = lean_unsigned_to_nat(0u);
v___x_642_ = lean_array_get_size(v_fvars_534_);
lean_inc_ref(v_fvars_534_);
lean_inc_ref(v_type_535_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_535_, v___x_641_, v___x_642_, v_fvars_534_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___y_645_; uint8_t v___y_646_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(v___y_643_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
lean_dec(v___y_643_);
if (v___y_646_ == 0)
{
if (lean_obj_tag(v___y_645_) == 1)
{
lean_object* v_val_647_; uint8_t v___x_648_; 
lean_dec_ref(v_type_535_);
v_val_647_ = lean_ctor_get(v___y_645_, 0);
lean_inc(v_val_647_);
lean_dec_ref_known(v___y_645_, 1);
v___x_648_ = lean_nat_dec_eq(v___x_642_, v___x_641_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; 
lean_dec(v_mvarId_524_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_a_537_);
lean_inc_ref(v_a_536_);
lean_inc_ref(v_fvars_534_);
v___x_649_ = lean_apply_11(v_finalize_528_, v_lctx_532_, v_localInsts_533_, v_fvars_534_, v_val_647_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
if (lean_ptr_tag(v___x_649_) == 0)
{
lean_object* v_a_650_; lean_object* v_snd_651_; 
v_a_650_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_a_650_);
lean_dec_ref_known(v___x_649_, 1);
v_snd_651_ = lean_ctor_get(v_a_650_, 1);
lean_inc(v_snd_651_);
lean_dec(v_a_650_);
v_mvarId_544_ = v_snd_651_;
v___y_545_ = v_a_536_;
v___y_546_ = v_a_537_;
v___y_547_ = v_a_538_;
v___y_548_ = v_a_539_;
v___y_549_ = v_a_540_;
v___y_550_ = v_a_541_;
goto v___jp_543_;
}
else
{
lean_dec_ref(v_fvars_534_);
lean_dec(v_i_531_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_649_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_649_);
lean_dec_ref(v___x_649_);
return _res;
}
}
else
{
lean_object* v___y_652_; uint8_t v___y_653_; 
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec_ref(v_finalize_528_);
lean_inc(v_mvarId_524_);
{
struct lean_results_1 _res = l_Lean_MVarId_setType___redArg(v_mvarId_524_, v_val_647_, v_a_539_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
lean_dec(v___y_652_);
v_mvarId_544_ = v_mvarId_524_;
v___y_545_ = v_a_536_;
v___y_546_ = v_a_537_;
v___y_547_ = v_a_538_;
v___y_548_ = v_a_539_;
v___y_549_ = v_a_540_;
v___y_550_ = v_a_541_;
goto v___jp_543_;
}
else
{
uint8_t v_tag_654_; 
lean_dec_ref(v_fvars_534_);
lean_dec(v_i_531_);
lean_dec(v_mvarId_524_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_654_};
return _res;
}
}
}
else
{
lean_object* v___x_655_; 
lean_dec(v___y_645_);
lean_dec(v_i_531_);
lean_dec(v_mvarId_524_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_a_537_);
lean_inc_ref(v_a_536_);
v___x_655_ = lean_apply_11(v_finalize_528_, v_lctx_532_, v_localInsts_533_, v_fvars_534_, v_type_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_655_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_655_);
lean_dec_ref(v___x_655_);
return _res;
}
}
else
{
uint8_t v_tag_656_; 
lean_dec_ref(v_type_535_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v___y_645_, v_tag_656_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec_ref(v_type_535_);
lean_dec_ref(v_fvars_534_);
lean_dec_ref(v_localInsts_533_);
lean_dec_ref(v_lctx_532_);
lean_dec(v_i_531_);
lean_dec_ref(v_finalize_528_);
lean_dec(v_mvarId_524_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_657_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_658_; 
lean_dec(v_i_531_);
lean_dec_ref(v_updateLocalInsts_530_);
lean_dec_ref(v_mkName_529_);
lean_dec(v_mvarId_524_);
lean_inc(v_a_541_);
lean_inc_ref(v_a_540_);
lean_inc(v_a_539_);
lean_inc_ref(v_a_538_);
lean_inc(v_a_537_);
lean_inc_ref(v_a_536_);
v___x_658_ = lean_apply_11(v_finalize_528_, v_lctx_532_, v_localInsts_533_, v_fvars_534_, v_type_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_658_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_658_);
lean_dec_ref(v___x_658_);
return _res;
}
v___jp_543_:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v___x_551_ = lean_nat_sub(v_max_525_, v_i_531_);
v___x_552_ = lean_array_get_size(v_names_526_);
v___x_553_ = l_Array_extract___redArg(v_names_526_, v_i_531_, v___x_552_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_544_, v___x_551_, v___x_553_, v_hygienic_527_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
lean_object* v_fst_556_; lean_object* v_snd_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_569_; 
v_fst_556_ = lean_ctor_get(v___y_554_, 0);
v_snd_557_ = lean_ctor_get(v___y_554_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v___y_554_);
if (v_isSharedCheck_569_ == 0)
{
v___x_559_ = v___y_554_;
v_isShared_560_ = v_isSharedCheck_569_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_snd_557_);
lean_inc(v_fst_556_);
lean_dec(v___y_554_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_569_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
size_t v_sz_561_; size_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_566_; 
v_sz_561_ = lean_array_size(v_fst_556_);
v___x_562_ = ((size_t)0ULL);
v___x_563_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(v_sz_561_, v___x_562_, v_fst_556_);
v___x_564_ = l_Array_append___redArg(v_fvars_534_, v___x_563_);
lean_dec_ref(v___x_563_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___x_564_);
v___x_566_ = v___x_559_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_snd_557_);
v___x_566_ = v_reuseFailAlloc_568_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
uint8_t v_tag_567_; 
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
}
else
{
uint8_t v_tag_570_; 
lean_dec_ref(v_fvars_534_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_570_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(lean_object* v_mvarId_659_, lean_object* v_max_660_, lean_object* v_names_661_, uint8_t v_hygienic_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = lean_nat_dec_eq(v_max_660_, v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; lean_object* v___f_673_; lean_object* v___f_674_; lean_object* v___y_675_; uint8_t v___y_676_; 
v___x_672_ = lean_box(v_hygienic_662_);
lean_inc_ref(v_names_661_);
v___f_673_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed), 10, 2);
lean_closure_set(v___f_673_, 0, v_names_661_);
lean_closure_set(v___f_673_, 1, v___x_672_);
v___f_674_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0));
lean_inc(v_mvarId_659_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_659_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
lean_object* v_userName_677_; lean_object* v_lctx_678_; lean_object* v_type_679_; lean_object* v_localInstances_680_; lean_object* v___f_681_; lean_object* v___x_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_userName_677_ = lean_ctor_get(v___y_675_, 0);
lean_inc(v_userName_677_);
v_lctx_678_ = lean_ctor_get(v___y_675_, 1);
lean_inc_ref_n(v_lctx_678_, 2);
v_type_679_ = lean_ctor_get(v___y_675_, 2);
lean_inc_ref_n(v_type_679_, 2);
v_localInstances_680_ = lean_ctor_get(v___y_675_, 4);
lean_inc_ref_n(v_localInstances_680_, 2);
lean_dec(v___y_675_);
lean_inc(v_mvarId_659_);
lean_inc(v_max_660_);
v___f_681_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed), 18, 7);
lean_closure_set(v___f_681_, 0, v___x_670_);
lean_closure_set(v___f_681_, 1, v_userName_677_);
lean_closure_set(v___f_681_, 2, v_lctx_678_);
lean_closure_set(v___f_681_, 3, v_localInstances_680_);
lean_closure_set(v___f_681_, 4, v_type_679_);
lean_closure_set(v___f_681_, 5, v_max_660_);
lean_closure_set(v___f_681_, 6, v_mvarId_659_);
v___x_682_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(v_mvarId_659_, v_max_660_, v_names_661_, v_hygienic_662_, v___f_681_, v___f_673_, v___f_674_, v___x_670_, v_lctx_678_, v_localInstances_680_, v___x_682_, v_type_679_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
lean_dec_ref(v_names_661_);
lean_dec(v_max_660_);
if (v___y_684_ == 0)
{
lean_object* v_fst_685_; lean_object* v_snd_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_697_; 
v_fst_685_ = lean_ctor_get(v___y_683_, 0);
v_snd_686_ = lean_ctor_get(v___y_683_, 1);
v_isSharedCheck_697_ = !lean_is_exclusive(v___y_683_);
if (v_isSharedCheck_697_ == 0)
{
v___x_688_ = v___y_683_;
v_isShared_689_ = v_isSharedCheck_697_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_snd_686_);
lean_inc(v_fst_685_);
lean_dec(v___y_683_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_697_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
size_t v_sz_690_; size_t v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
v_sz_690_ = lean_array_size(v_fst_685_);
v___x_691_ = ((size_t)0ULL);
v___x_692_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(v_sz_690_, v___x_691_, v_fst_685_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v___x_692_);
v___x_694_ = v___x_688_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_snd_686_);
v___x_694_ = v_reuseFailAlloc_696_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
uint8_t v_tag_695_; 
v_tag_695_ = 0;
struct lean_results_1 _res = {v___x_694_, v_tag_695_};
return _res;
}
}
}
else
{
uint8_t v_tag_698_; 
v_tag_698_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_698_};
return _res;
}
}
else
{
uint8_t v_tag_699_; 
lean_dec_ref(v___f_673_);
lean_dec_ref(v_names_661_);
lean_dec(v_max_660_);
lean_dec(v_mvarId_659_);
v_tag_699_ = 1;
struct lean_results_1 _res = {v___y_675_, v_tag_699_};
return _res;
}
}
else
{
lean_object* v___x_700_; lean_object* v___x_701_; uint8_t v_tag_702_; 
lean_dec_ref(v_names_661_);
lean_dec(v_max_660_);
v___x_700_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v_mvarId_659_);
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___boxed(lean_object* v_mvarId_703_, lean_object* v_max_704_, lean_object* v_names_705_, lean_object* v_hygienic_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
uint8_t v_hygienic_boxed_714_; lean_object* v_res_715_; 
v_hygienic_boxed_714_ = lean_unbox(v_hygienic_706_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_703_, v_max_704_, v_names_705_, v_hygienic_boxed_714_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
v_res_715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_715_, 0, _res.v0);
}
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit___boxed(lean_object** _args){
lean_object* v_mvarId_716_ = _args[0];
lean_object* v_max_717_ = _args[1];
lean_object* v_names_718_ = _args[2];
lean_object* v_hygienic_719_ = _args[3];
lean_object* v_finalize_720_ = _args[4];
lean_object* v_mkName_721_ = _args[5];
lean_object* v_updateLocalInsts_722_ = _args[6];
lean_object* v_i_723_ = _args[7];
lean_object* v_lctx_724_ = _args[8];
lean_object* v_localInsts_725_ = _args[9];
lean_object* v_fvars_726_ = _args[10];
lean_object* v_type_727_ = _args[11];
lean_object* v_a_728_ = _args[12];
lean_object* v_a_729_ = _args[13];
lean_object* v_a_730_ = _args[14];
lean_object* v_a_731_ = _args[15];
lean_object* v_a_732_ = _args[16];
lean_object* v_a_733_ = _args[17];
lean_object* v_a_734_ = _args[18];
_start:
{
uint8_t v_hygienic_boxed_735_; lean_object* v_res_736_; 
v_hygienic_boxed_735_ = lean_unbox(v_hygienic_719_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(v_mvarId_716_, v_max_717_, v_names_718_, v_hygienic_boxed_735_, v_finalize_720_, v_mkName_721_, v_updateLocalInsts_722_, v_i_723_, v_lctx_724_, v_localInsts_725_, v_fvars_726_, v_type_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec_ref(v_names_718_);
lean_dec(v_max_717_);
return v_res_736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_742_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___boxed(lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(lean_object* v_mvarId_754_, lean_object* v_fvars_755_, lean_object* v_mvarIdPending_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
return l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v_mvarId_754_, v_fvars_755_, v_mvarIdPending_756_, v___y_758_);
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___boxed(lean_object* v_mvarId_764_, lean_object* v_fvars_765_, lean_object* v_mvarIdPending_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v_res_772_; 
{
struct lean_results_1 _res = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(v_mvarId_764_, v_fvars_765_, v_mvarIdPending_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_);
v_res_772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_772_, 0, _res.v0);
}
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
return v_res_772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(lean_object* v_mvarId_773_, lean_object* v_val_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_773_, v_val_774_, v___y_776_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___boxed(lean_object* v_mvarId_782_, lean_object* v_val_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(v_mvarId_782_, v_val_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5(lean_object* v_00_u03b2_790_, lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_x_791_, v_x_792_, v_x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_795_, lean_object* v_x_796_, size_t v_x_797_, size_t v_x_798_, lean_object* v_x_799_, lean_object* v_x_800_){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_796_, v_x_797_, v_x_798_, v_x_799_, v_x_800_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b2_802_, lean_object* v_x_803_, lean_object* v_x_804_, lean_object* v_x_805_, lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
size_t v_x_12167__boxed_808_; size_t v_x_12168__boxed_809_; lean_object* v_res_810_; 
v_x_12167__boxed_808_ = lean_unbox_usize(v_x_804_);
lean_dec(v_x_804_);
v_x_12168__boxed_809_ = lean_unbox_usize(v_x_805_);
lean_dec(v_x_805_);
v_res_810_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6(v_00_u03b2_802_, v_x_803_, v_x_12167__boxed_808_, v_x_12168__boxed_809_, v_x_806_, v_x_807_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9(lean_object* v_00_u03b2_811_, lean_object* v_n_812_, lean_object* v_k_813_, lean_object* v_v_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(v_n_812_, v_k_813_, v_v_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10(lean_object* v_00_u03b2_816_, size_t v_depth_817_, lean_object* v_keys_818_, lean_object* v_vals_819_, lean_object* v_heq_820_, lean_object* v_i_821_, lean_object* v_entries_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_depth_817_, v_keys_818_, v_vals_819_, v_i_821_, v_entries_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___boxed(lean_object* v_00_u03b2_824_, lean_object* v_depth_825_, lean_object* v_keys_826_, lean_object* v_vals_827_, lean_object* v_heq_828_, lean_object* v_i_829_, lean_object* v_entries_830_){
_start:
{
size_t v_depth_boxed_831_; lean_object* v_res_832_; 
v_depth_boxed_831_ = lean_unbox_usize(v_depth_825_);
lean_dec(v_depth_825_);
v_res_832_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10(v_00_u03b2_824_, v_depth_boxed_831_, v_keys_826_, v_vals_827_, v_heq_828_, v_i_829_, v_entries_830_);
lean_dec_ref(v_vals_827_);
lean_dec_ref(v_keys_826_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10(lean_object* v_00_u03b2_833_, lean_object* v_x_834_, lean_object* v_x_835_, lean_object* v_x_836_, lean_object* v_x_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(v_x_834_, v_x_835_, v_x_836_, v_x_837_);
return v___x_838_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat(void){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = lean_unsigned_to_nat(1000000u);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl(lean_object* v_x_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = lean_obj_tag_nat(v_x_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl___boxed(lean_object* v_x_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl(v_x_842_);
lean_dec(v_x_842_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(lean_object* v_t_844_, lean_object* v_k_845_){
_start:
{
if (!lean_is_scalar(v_t_844_))
{
lean_object* v_newDecls_846_; lean_object* v_mvarId_847_; lean_object* v___x_848_; 
v_newDecls_846_ = lean_ctor_get(v_t_844_, 0);
lean_inc_ref(v_newDecls_846_);
v_mvarId_847_ = lean_ctor_get(v_t_844_, 1);
lean_inc(v_mvarId_847_);
lean_dec_ref_known(v_t_844_, 2);
v___x_848_ = lean_apply_2(v_k_845_, v_newDecls_846_, v_mvarId_847_);
return v___x_848_;
}
else
{
return v_k_845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim(lean_object* v_motive_849_, lean_object* v_ctorIdx_850_, lean_object* v_t_851_, lean_object* v_h_852_, lean_object* v_k_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_851_, v_k_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___boxed(lean_object* v_motive_855_, lean_object* v_ctorIdx_856_, lean_object* v_t_857_, lean_object* v_h_858_, lean_object* v_k_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_Lean_Meta_Sym_IntrosResult_ctorElim(v_motive_855_, v_ctorIdx_856_, v_t_857_, v_h_858_, v_k_859_);
lean_dec(v_ctorIdx_856_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim___redArg(lean_object* v_t_861_, lean_object* v_failed_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_861_, v_failed_862_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim(lean_object* v_motive_864_, lean_object* v_t_865_, lean_object* v_h_866_, lean_object* v_failed_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_865_, v_failed_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim___redArg(lean_object* v_t_869_, lean_object* v_goal_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_869_, v_goal_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim(lean_object* v_motive_872_, lean_object* v_t_873_, lean_object* v_h_874_, lean_object* v_goal_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_873_, v_goal_875_);
return v___x_876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_intros(lean_object* v_mvarId_877_, lean_object* v_names_878_, uint8_t v_hygienic_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_){
_start:
{
lean_object* v_result_888_; lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; 
v___x_904_ = lean_array_get_size(v_names_878_);
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_nat_dec_eq(v___x_904_, v___x_905_);
if (v___x_906_ == 0)
{
lean_object* v___y_907_; uint8_t v___y_908_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_877_, v___x_904_, v_names_878_, v_hygienic_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
v___y_907_ = _res.v0;
v___y_908_ = _res.v1;
}
if (v___y_908_ == 0)
{
v_result_888_ = v___y_907_;
goto v___jp_887_;
}
else
{
uint8_t v_tag_909_; 
v_tag_909_ = 1;
struct lean_results_1 _res = {v___y_907_, v_tag_909_};
return _res;
}
}
else
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___y_912_; uint8_t v___y_913_; 
lean_dec_ref(v_names_878_);
v___x_910_ = lean_unsigned_to_nat(1000000u);
v___x_911_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_877_, v___x_910_, v___x_911_, v_hygienic_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
if (v___y_913_ == 0)
{
v_result_888_ = v___y_912_;
goto v___jp_887_;
}
else
{
uint8_t v_tag_914_; 
v_tag_914_ = 1;
struct lean_results_1 _res = {v___y_912_, v_tag_914_};
return _res;
}
}
v___jp_887_:
{
lean_object* v_fst_889_; lean_object* v_snd_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_903_; 
v_fst_889_ = lean_ctor_get(v_result_888_, 0);
v_snd_890_ = lean_ctor_get(v_result_888_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v_result_888_);
if (v_isSharedCheck_903_ == 0)
{
v___x_892_ = v_result_888_;
v_isShared_893_ = v_isSharedCheck_903_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_snd_890_);
lean_inc(v_fst_889_);
lean_dec(v_result_888_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_903_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_894_; lean_object* v___x_895_; uint8_t v___x_896_; 
v___x_894_ = lean_array_get_size(v_fst_889_);
v___x_895_ = lean_unsigned_to_nat(0u);
v___x_896_ = lean_nat_dec_eq(v___x_894_, v___x_895_);
if (v___x_896_ == 0)
{
lean_object* v___x_898_; 
if (v_isShared_893_ == 0)
{
lean_ctor_set_tag(v___x_892_, 1);
v___x_898_ = v___x_892_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_fst_889_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_snd_890_);
v___x_898_ = v_reuseFailAlloc_900_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
uint8_t v_tag_899_; 
v_tag_899_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_899_};
return _res;
}
}
else
{
lean_object* v___x_901_; uint8_t v_tag_902_; 
lean_del_object(v___x_892_);
lean_dec(v_snd_890_);
lean_dec(v_fst_889_);
v___x_901_ = lean_box(0);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_902_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros___boxed(lean_object* v_mvarId_915_, lean_object* v_names_916_, lean_object* v_hygienic_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
uint8_t v_hygienic_boxed_925_; lean_object* v_res_926_; 
v_hygienic_boxed_925_ = lean_unbox(v_hygienic_917_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_intros(v_mvarId_915_, v_names_916_, v_hygienic_boxed_925_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_introN(lean_object* v_mvarId_927_, lean_object* v_num_928_, uint8_t v_hygienic_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v___x_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
v___x_937_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
lean_inc(v_num_928_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_927_, v_num_928_, v___x_937_, v_hygienic_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
lean_object* v_fst_940_; lean_object* v_snd_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_953_; 
v_fst_940_ = lean_ctor_get(v___y_938_, 0);
v_snd_941_ = lean_ctor_get(v___y_938_, 1);
v_isSharedCheck_953_ = !lean_is_exclusive(v___y_938_);
if (v_isSharedCheck_953_ == 0)
{
v___x_943_ = v___y_938_;
v_isShared_944_ = v_isSharedCheck_953_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_snd_941_);
lean_inc(v_fst_940_);
lean_dec(v___y_938_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_953_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_945_ = lean_array_get_size(v_fst_940_);
v___x_946_ = lean_nat_dec_eq(v___x_945_, v_num_928_);
lean_dec(v_num_928_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; uint8_t v_tag_948_; 
lean_del_object(v___x_943_);
lean_dec(v_snd_941_);
lean_dec(v_fst_940_);
v___x_947_ = lean_box(0);
v_tag_948_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_948_};
return _res;
}
else
{
lean_object* v___x_950_; 
if (v_isShared_944_ == 0)
{
lean_ctor_set_tag(v___x_943_, 1);
v___x_950_ = v___x_943_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_fst_940_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v_snd_941_);
v___x_950_ = v_reuseFailAlloc_952_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
uint8_t v_tag_951_; 
v_tag_951_ = 0;
struct lean_results_1 _res = {v___x_950_, v_tag_951_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_954_; 
lean_dec(v_num_928_);
v_tag_954_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_954_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN___boxed(lean_object* v_mvarId_955_, lean_object* v_num_956_, lean_object* v_hygienic_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
uint8_t v_hygienic_boxed_965_; lean_object* v_res_966_; 
v_hygienic_boxed_965_ = lean_unbox(v_hygienic_957_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_introN(v_mvarId_955_, v_num_956_, v_hygienic_boxed_965_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
v_res_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_966_, 0, _res.v0);
}
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
return v_res_966_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_IsClass(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_IsClass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat = _init_l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat();
lean_mark_persistent(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Intro(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_IsClass(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_IsClass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Intro(builtin);
}
#ifdef __cplusplus
}
#endif
