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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_Sym_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_LocalDeclKind_ofBinderName(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
lean_object* l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkAppBVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1_value;
static const lean_array_object l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(lean_object* v_max_1_, lean_object* v_i_2_, lean_object* v_type_3_, lean_object* v_body_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_nat_dec_le(v_max_1_, v_i_2_);
if (v___x_5_ == 0)
{
switch(lean_obj_tag(v_type_3_))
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(lean_object* v_fvarId_38_, lean_object* v___y_39_){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = l_Lean_Expr_fvar___override(v_fvarId_38_);
v___x_42_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_41_, v___y_39_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg___boxed(lean_object* v_fvarId_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_fvarId_43_, v___y_44_);
lean_dec(v___y_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(lean_object* v_fvarId_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_fvarId_47_, v___y_49_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___boxed(lean_object* v_fvarId_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2(v_fvarId_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(size_t v_sz_65_, size_t v_i_66_, lean_object* v_bs_67_){
_start:
{
uint8_t v___x_68_; 
v___x_68_ = lean_usize_dec_lt(v_i_66_, v_sz_65_);
if (v___x_68_ == 0)
{
return v_bs_67_;
}
else
{
lean_object* v_v_69_; lean_object* v___x_70_; lean_object* v_bs_x27_71_; lean_object* v___x_72_; size_t v___x_73_; size_t v___x_74_; lean_object* v___x_75_; 
v_v_69_ = lean_array_uget(v_bs_67_, v_i_66_);
v___x_70_ = lean_unsigned_to_nat(0u);
v_bs_x27_71_ = lean_array_uset(v_bs_67_, v_i_66_, v___x_70_);
v___x_72_ = l_Lean_Expr_fvarId_x21(v_v_69_);
lean_dec(v_v_69_);
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_66_, v___x_73_);
v___x_75_ = lean_array_uset(v_bs_x27_71_, v_i_66_, v___x_72_);
v_i_66_ = v___x_74_;
v_bs_67_ = v___x_75_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6___boxed(lean_object* v_sz_77_, lean_object* v_i_78_, lean_object* v_bs_79_){
_start:
{
size_t v_sz_boxed_80_; size_t v_i_boxed_81_; lean_object* v_res_82_; 
v_sz_boxed_80_ = lean_unbox_usize(v_sz_77_);
lean_dec(v_sz_77_);
v_i_boxed_81_ = lean_unbox_usize(v_i_78_);
lean_dec(v_i_78_);
v_res_82_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(v_sz_boxed_80_, v_i_boxed_81_, v_bs_79_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(lean_object* v_x_83_, lean_object* v_x_84_, lean_object* v_x_85_, lean_object* v_x_86_){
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(lean_object* v_n_113_, lean_object* v_k_114_, lean_object* v_v_115_){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(v_n_113_, v___x_116_, v_k_114_, v_v_115_);
return v___x_117_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(lean_object* v_x_119_, size_t v_x_120_, size_t v_x_121_, lean_object* v_x_122_, lean_object* v_x_123_){
_start:
{
if (lean_obj_tag(v_x_119_) == 0)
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
lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_168_; 
lean_inc_ref(v_es_124_);
v_isSharedCheck_168_ = !lean_is_exclusive(v_x_119_);
if (v_isSharedCheck_168_ == 0)
{
lean_object* v_unused_169_; 
v_unused_169_ = lean_ctor_get(v_x_119_, 0);
lean_dec(v_unused_169_);
v___x_131_ = v_x_119_;
v_isShared_132_ = v_isSharedCheck_168_;
goto v_resetjp_130_;
}
else
{
lean_dec(v_x_119_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_168_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v_v_133_; lean_object* v___x_134_; lean_object* v_xs_x27_135_; lean_object* v___y_137_; 
v_v_133_ = lean_array_fget(v_es_124_, v_j_127_);
v___x_134_ = lean_box(0);
v_xs_x27_135_ = lean_array_fset(v_es_124_, v_j_127_, v___x_134_);
switch(lean_obj_tag(v_v_133_))
{
case 0:
{
lean_object* v_key_142_; lean_object* v_val_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_153_; 
v_key_142_ = lean_ctor_get(v_v_133_, 0);
v_val_143_ = lean_ctor_get(v_v_133_, 1);
v_isSharedCheck_153_ = !lean_is_exclusive(v_v_133_);
if (v_isSharedCheck_153_ == 0)
{
v___x_145_ = v_v_133_;
v_isShared_146_ = v_isSharedCheck_153_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_val_143_);
lean_inc(v_key_142_);
lean_dec(v_v_133_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_153_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
uint8_t v___x_147_; 
v___x_147_ = l_Lean_instBEqMVarId_beq(v_x_122_, v_key_142_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; 
lean_del_object(v___x_145_);
v___x_148_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_142_, v_val_143_, v_x_122_, v_x_123_);
v___x_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
v___y_137_ = v___x_149_;
goto v___jp_136_;
}
else
{
lean_object* v___x_151_; 
lean_dec(v_val_143_);
lean_dec(v_key_142_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 1, v_x_123_);
lean_ctor_set(v___x_145_, 0, v_x_122_);
v___x_151_ = v___x_145_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_x_122_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_x_123_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
v___y_137_ = v___x_151_;
goto v___jp_136_;
}
}
}
}
case 1:
{
lean_object* v_node_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_166_; 
v_node_154_ = lean_ctor_get(v_v_133_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v_v_133_);
if (v_isSharedCheck_166_ == 0)
{
v___x_156_ = v_v_133_;
v_isShared_157_ = v_isSharedCheck_166_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_node_154_);
lean_dec(v_v_133_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_166_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
size_t v___x_158_; size_t v___x_159_; size_t v___x_160_; size_t v___x_161_; lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_158_ = ((size_t)5ULL);
v___x_159_ = lean_usize_shift_right(v_x_120_, v___x_158_);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_add(v_x_121_, v___x_160_);
v___x_162_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_node_154_, v___x_159_, v___x_161_, v_x_122_, v_x_123_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 0, v___x_162_);
v___x_164_ = v___x_156_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_162_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
v___y_137_ = v___x_164_;
goto v___jp_136_;
}
}
}
default: 
{
lean_object* v___x_167_; 
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v_x_122_);
lean_ctor_set(v___x_167_, 1, v_x_123_);
v___y_137_ = v___x_167_;
goto v___jp_136_;
}
}
v___jp_136_:
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_array_fset(v_xs_x27_135_, v_j_127_, v___y_137_);
lean_dec(v_j_127_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 0, v___x_138_);
v___x_140_ = v___x_131_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_138_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
}
else
{
lean_object* v_ks_170_; lean_object* v_vs_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_189_; 
v_ks_170_ = lean_ctor_get(v_x_119_, 0);
v_vs_171_ = lean_ctor_get(v_x_119_, 1);
v_isSharedCheck_189_ = !lean_is_exclusive(v_x_119_);
if (v_isSharedCheck_189_ == 0)
{
v___x_173_ = v_x_119_;
v_isShared_174_ = v_isSharedCheck_189_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_vs_171_);
lean_inc(v_ks_170_);
lean_dec(v_x_119_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_189_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_176_; 
if (v_isShared_174_ == 0)
{
v___x_176_ = v___x_173_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_ks_170_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_vs_171_);
v___x_176_ = v_reuseFailAlloc_188_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v_newNode_177_; size_t v___x_178_; uint8_t v___x_179_; 
v_newNode_177_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(v___x_176_, v_x_122_, v_x_123_);
v___x_178_ = ((size_t)7ULL);
v___x_179_ = lean_usize_dec_le(v___x_178_, v_x_121_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_180_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_177_);
v___x_181_ = lean_unsigned_to_nat(4u);
v___x_182_ = lean_nat_dec_lt(v___x_180_, v___x_181_);
lean_dec(v___x_180_);
if (v___x_182_ == 0)
{
lean_object* v_ks_183_; lean_object* v_vs_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v_ks_183_ = lean_ctor_get(v_newNode_177_, 0);
lean_inc_ref(v_ks_183_);
v_vs_184_ = lean_ctor_get(v_newNode_177_, 1);
lean_inc_ref(v_vs_184_);
lean_dec_ref(v_newNode_177_);
v___x_185_ = lean_unsigned_to_nat(0u);
v___x_186_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_187_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_x_121_, v_ks_183_, v_vs_184_, v___x_185_, v___x_186_);
lean_dec_ref(v_vs_184_);
lean_dec_ref(v_ks_183_);
return v___x_187_;
}
else
{
return v_newNode_177_;
}
}
else
{
return v_newNode_177_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(size_t v_depth_190_, lean_object* v_keys_191_, lean_object* v_vals_192_, lean_object* v_i_193_, lean_object* v_entries_194_){
_start:
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = lean_array_get_size(v_keys_191_);
v___x_196_ = lean_nat_dec_lt(v_i_193_, v___x_195_);
if (v___x_196_ == 0)
{
lean_dec(v_i_193_);
return v_entries_194_;
}
else
{
lean_object* v_k_197_; lean_object* v_v_198_; uint64_t v___x_199_; size_t v_h_200_; size_t v___x_201_; lean_object* v___x_202_; size_t v___x_203_; size_t v___x_204_; size_t v___x_205_; size_t v_h_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v_k_197_ = lean_array_fget_borrowed(v_keys_191_, v_i_193_);
v_v_198_ = lean_array_fget_borrowed(v_vals_192_, v_i_193_);
v___x_199_ = l_Lean_instHashableMVarId_hash(v_k_197_);
v_h_200_ = lean_uint64_to_usize(v___x_199_);
v___x_201_ = ((size_t)5ULL);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_sub(v_depth_190_, v___x_203_);
v___x_205_ = lean_usize_mul(v___x_201_, v___x_204_);
v_h_206_ = lean_usize_shift_right(v_h_200_, v___x_205_);
v___x_207_ = lean_nat_add(v_i_193_, v___x_202_);
lean_dec(v_i_193_);
lean_inc(v_v_198_);
lean_inc(v_k_197_);
v___x_208_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_entries_194_, v_h_206_, v_depth_190_, v_k_197_, v_v_198_);
v_i_193_ = v___x_207_;
v_entries_194_ = v___x_208_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg___boxed(lean_object* v_depth_210_, lean_object* v_keys_211_, lean_object* v_vals_212_, lean_object* v_i_213_, lean_object* v_entries_214_){
_start:
{
size_t v_depth_boxed_215_; lean_object* v_res_216_; 
v_depth_boxed_215_ = lean_unbox_usize(v_depth_210_);
lean_dec(v_depth_210_);
v_res_216_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_depth_boxed_215_, v_keys_211_, v_vals_212_, v_i_213_, v_entries_214_);
lean_dec_ref(v_vals_212_);
lean_dec_ref(v_keys_211_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_x_217_, lean_object* v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_, lean_object* v_x_221_){
_start:
{
size_t v_x_13129__boxed_222_; size_t v_x_13130__boxed_223_; lean_object* v_res_224_; 
v_x_13129__boxed_222_ = lean_unbox_usize(v_x_218_);
lean_dec(v_x_218_);
v_x_13130__boxed_223_ = lean_unbox_usize(v_x_219_);
lean_dec(v_x_219_);
v_res_224_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_217_, v_x_13129__boxed_222_, v_x_13130__boxed_223_, v_x_220_, v_x_221_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(lean_object* v_x_225_, lean_object* v_x_226_, lean_object* v_x_227_){
_start:
{
uint64_t v___x_228_; size_t v___x_229_; size_t v___x_230_; lean_object* v___x_231_; 
v___x_228_ = l_Lean_instHashableMVarId_hash(v_x_226_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = ((size_t)1ULL);
v___x_231_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_225_, v___x_229_, v___x_230_, v_x_226_, v_x_227_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(lean_object* v_mvarId_232_, lean_object* v_fvars_233_, lean_object* v_mvarIdPending_234_, lean_object* v___y_235_){
_start:
{
lean_object* v___x_237_; lean_object* v_mctx_238_; lean_object* v_cache_239_; lean_object* v_zetaDeltaFVarIds_240_; lean_object* v_postponed_241_; lean_object* v_diag_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_272_; 
v___x_237_ = lean_st_ref_take(v___y_235_);
v_mctx_238_ = lean_ctor_get(v___x_237_, 0);
v_cache_239_ = lean_ctor_get(v___x_237_, 1);
v_zetaDeltaFVarIds_240_ = lean_ctor_get(v___x_237_, 2);
v_postponed_241_ = lean_ctor_get(v___x_237_, 3);
v_diag_242_ = lean_ctor_get(v___x_237_, 4);
v_isSharedCheck_272_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_272_ == 0)
{
v___x_244_ = v___x_237_;
v_isShared_245_ = v_isSharedCheck_272_;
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
v_isShared_245_ = v_isSharedCheck_272_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v_depth_246_; lean_object* v_levelAssignDepth_247_; lean_object* v_lmvarCounter_248_; lean_object* v_mvarCounter_249_; lean_object* v_lDecls_250_; lean_object* v_decls_251_; lean_object* v_userNames_252_; lean_object* v_lAssignment_253_; lean_object* v_eAssignment_254_; lean_object* v_dAssignment_255_; lean_object* v_instanceTypedMVars_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_271_; 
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
v_isSharedCheck_271_ = !lean_is_exclusive(v_mctx_238_);
if (v_isSharedCheck_271_ == 0)
{
v___x_258_ = v_mctx_238_;
v_isShared_259_ = v_isSharedCheck_271_;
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
v_isShared_259_ = v_isSharedCheck_271_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_260_ = lean_box(0);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_fvars_233_);
lean_ctor_set(v___x_261_, 1, v_mvarIdPending_234_);
v___x_262_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_dAssignment_255_, v_mvarId_232_, v___x_261_);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 9, v___x_262_);
v___x_264_ = v___x_258_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_depth_246_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_levelAssignDepth_247_);
lean_ctor_set(v_reuseFailAlloc_270_, 2, v_lmvarCounter_248_);
lean_ctor_set(v_reuseFailAlloc_270_, 3, v_mvarCounter_249_);
lean_ctor_set(v_reuseFailAlloc_270_, 4, v_lDecls_250_);
lean_ctor_set(v_reuseFailAlloc_270_, 5, v_decls_251_);
lean_ctor_set(v_reuseFailAlloc_270_, 6, v_userNames_252_);
lean_ctor_set(v_reuseFailAlloc_270_, 7, v_lAssignment_253_);
lean_ctor_set(v_reuseFailAlloc_270_, 8, v_eAssignment_254_);
lean_ctor_set(v_reuseFailAlloc_270_, 9, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_270_, 10, v_instanceTypedMVars_256_);
v___x_264_ = v_reuseFailAlloc_270_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_object* v___x_266_; 
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 0, v___x_264_);
v___x_266_ = v___x_244_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_cache_239_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_zetaDeltaFVarIds_240_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v_postponed_241_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v_diag_242_);
v___x_266_ = v_reuseFailAlloc_269_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_st_ref_put(v___y_235_, v___x_266_);
v___x_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_268_, 0, v___x_260_);
return v___x_268_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg___boxed(lean_object* v_mvarId_273_, lean_object* v_fvars_274_, lean_object* v_mvarIdPending_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v_mvarId_273_, v_fvars_274_, v_mvarIdPending_275_, v___y_276_);
lean_dec(v___y_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(lean_object* v_mvarId_279_, lean_object* v_val_280_, lean_object* v___y_281_){
_start:
{
lean_object* v___x_283_; lean_object* v_mctx_284_; lean_object* v_cache_285_; lean_object* v_zetaDeltaFVarIds_286_; lean_object* v_postponed_287_; lean_object* v_diag_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_317_; 
v___x_283_ = lean_st_ref_take(v___y_281_);
v_mctx_284_ = lean_ctor_get(v___x_283_, 0);
v_cache_285_ = lean_ctor_get(v___x_283_, 1);
v_zetaDeltaFVarIds_286_ = lean_ctor_get(v___x_283_, 2);
v_postponed_287_ = lean_ctor_get(v___x_283_, 3);
v_diag_288_ = lean_ctor_get(v___x_283_, 4);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_317_ == 0)
{
v___x_290_ = v___x_283_;
v_isShared_291_ = v_isSharedCheck_317_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_diag_288_);
lean_inc(v_postponed_287_);
lean_inc(v_zetaDeltaFVarIds_286_);
lean_inc(v_cache_285_);
lean_inc(v_mctx_284_);
lean_dec(v___x_283_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_317_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v_depth_292_; lean_object* v_levelAssignDepth_293_; lean_object* v_lmvarCounter_294_; lean_object* v_mvarCounter_295_; lean_object* v_lDecls_296_; lean_object* v_decls_297_; lean_object* v_userNames_298_; lean_object* v_lAssignment_299_; lean_object* v_eAssignment_300_; lean_object* v_dAssignment_301_; lean_object* v_instanceTypedMVars_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_316_; 
v_depth_292_ = lean_ctor_get(v_mctx_284_, 0);
v_levelAssignDepth_293_ = lean_ctor_get(v_mctx_284_, 1);
v_lmvarCounter_294_ = lean_ctor_get(v_mctx_284_, 2);
v_mvarCounter_295_ = lean_ctor_get(v_mctx_284_, 3);
v_lDecls_296_ = lean_ctor_get(v_mctx_284_, 4);
v_decls_297_ = lean_ctor_get(v_mctx_284_, 5);
v_userNames_298_ = lean_ctor_get(v_mctx_284_, 6);
v_lAssignment_299_ = lean_ctor_get(v_mctx_284_, 7);
v_eAssignment_300_ = lean_ctor_get(v_mctx_284_, 8);
v_dAssignment_301_ = lean_ctor_get(v_mctx_284_, 9);
v_instanceTypedMVars_302_ = lean_ctor_get(v_mctx_284_, 10);
v_isSharedCheck_316_ = !lean_is_exclusive(v_mctx_284_);
if (v_isSharedCheck_316_ == 0)
{
v___x_304_ = v_mctx_284_;
v_isShared_305_ = v_isSharedCheck_316_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_instanceTypedMVars_302_);
lean_inc(v_dAssignment_301_);
lean_inc(v_eAssignment_300_);
lean_inc(v_lAssignment_299_);
lean_inc(v_userNames_298_);
lean_inc(v_decls_297_);
lean_inc(v_lDecls_296_);
lean_inc(v_mvarCounter_295_);
lean_inc(v_lmvarCounter_294_);
lean_inc(v_levelAssignDepth_293_);
lean_inc(v_depth_292_);
lean_dec(v_mctx_284_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_316_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_309_; 
v___x_306_ = lean_box(0);
v___x_307_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_eAssignment_300_, v_mvarId_279_, v_val_280_);
if (v_isShared_305_ == 0)
{
lean_ctor_set(v___x_304_, 8, v___x_307_);
v___x_309_ = v___x_304_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_depth_292_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_levelAssignDepth_293_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_lmvarCounter_294_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v_mvarCounter_295_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v_lDecls_296_);
lean_ctor_set(v_reuseFailAlloc_315_, 5, v_decls_297_);
lean_ctor_set(v_reuseFailAlloc_315_, 6, v_userNames_298_);
lean_ctor_set(v_reuseFailAlloc_315_, 7, v_lAssignment_299_);
lean_ctor_set(v_reuseFailAlloc_315_, 8, v___x_307_);
lean_ctor_set(v_reuseFailAlloc_315_, 9, v_dAssignment_301_);
lean_ctor_set(v_reuseFailAlloc_315_, 10, v_instanceTypedMVars_302_);
v___x_309_ = v_reuseFailAlloc_315_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
lean_object* v___x_311_; 
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 0, v___x_309_);
v___x_311_ = v___x_290_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_cache_285_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v_zetaDeltaFVarIds_286_);
lean_ctor_set(v_reuseFailAlloc_314_, 3, v_postponed_287_);
lean_ctor_set(v_reuseFailAlloc_314_, 4, v_diag_288_);
v___x_311_ = v_reuseFailAlloc_314_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_st_ref_put(v___y_281_, v___x_311_);
v___x_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_313_, 0, v___x_306_);
return v___x_313_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg___boxed(lean_object* v_mvarId_318_, lean_object* v_val_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_318_, v_val_319_, v___y_320_);
lean_dec(v___y_320_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(lean_object* v___x_323_, lean_object* v_userName_324_, lean_object* v_lctx_325_, lean_object* v_localInstances_326_, lean_object* v_type_327_, lean_object* v_max_328_, lean_object* v_mvarId_329_, lean_object* v_lctx_330_, lean_object* v_localInsts_331_, lean_object* v_fvars_332_, lean_object* v_type_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_array_get_size(v_fvars_332_);
v___x_342_ = lean_nat_dec_eq(v___x_341_, v___x_323_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; 
lean_inc_ref(v_fvars_332_);
lean_inc(v___x_323_);
v___x_343_ = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_333_, v___x_323_, v___x_341_, v_fvars_332_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
if (lean_obj_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; uint8_t v___x_345_; lean_object* v___x_346_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_a_344_);
lean_dec_ref_known(v___x_343_, 1);
v___x_345_ = 2;
lean_inc(v___x_323_);
v___x_346_ = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_330_, v_localInsts_331_, v_a_344_, v___x_345_, v_userName_324_, v___x_323_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
if (lean_obj_tag(v___x_346_) == 0)
{
lean_object* v_a_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_a_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_a_347_);
lean_dec_ref_known(v___x_346_, 1);
v___x_348_ = l_Lean_Expr_mvarId_x21(v_a_347_);
lean_dec(v_a_347_);
v___x_349_ = lean_box(0);
lean_inc(v___x_323_);
lean_inc_ref(v_type_327_);
v___x_350_ = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_325_, v_localInstances_326_, v_type_327_, v___x_345_, v___x_349_, v___x_323_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
if (lean_obj_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
lean_inc_n(v_a_351_, 2);
lean_dec_ref_known(v___x_350_, 1);
v___x_352_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkAppBVars(v_a_351_, v___x_341_);
v___x_353_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_mkValueLoop(v_max_328_, v___x_323_, v_type_327_, v___x_352_);
lean_dec_ref(v___x_352_);
lean_dec(v___x_323_);
v___x_354_ = l_Lean_Expr_mvarId_x21(v_a_351_);
lean_dec(v_a_351_);
lean_inc(v___x_348_);
lean_inc_ref(v_fvars_332_);
v___x_355_ = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v___x_354_, v_fvars_332_, v___x_348_, v___y_337_);
if (lean_obj_tag(v___x_355_) == 0)
{
lean_object* v___x_356_; 
lean_dec_ref_known(v___x_355_, 1);
v___x_356_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_329_, v___x_353_, v___y_337_);
if (lean_obj_tag(v___x_356_) == 0)
{
lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_364_; 
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_364_ == 0)
{
lean_object* v_unused_365_; 
v_unused_365_ = lean_ctor_get(v___x_356_, 0);
lean_dec(v_unused_365_);
v___x_358_ = v___x_356_;
v_isShared_359_ = v_isSharedCheck_364_;
goto v_resetjp_357_;
}
else
{
lean_dec(v___x_356_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_364_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_360_; lean_object* v___x_362_; 
v___x_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_360_, 0, v_fvars_332_);
lean_ctor_set(v___x_360_, 1, v___x_348_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 0, v___x_360_);
v___x_362_ = v___x_358_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_360_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
else
{
lean_object* v_a_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_373_; 
lean_dec(v___x_348_);
lean_dec_ref(v_fvars_332_);
v_a_366_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_373_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_373_ == 0)
{
v___x_368_ = v___x_356_;
v_isShared_369_ = v_isSharedCheck_373_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_a_366_);
lean_dec(v___x_356_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_373_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_371_; 
if (v_isShared_369_ == 0)
{
v___x_371_ = v___x_368_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_a_366_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
else
{
lean_object* v_a_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_381_; 
lean_dec_ref(v___x_353_);
lean_dec(v___x_348_);
lean_dec_ref(v_fvars_332_);
lean_dec(v_mvarId_329_);
v_a_374_ = lean_ctor_get(v___x_355_, 0);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_381_ == 0)
{
v___x_376_ = v___x_355_;
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_a_374_);
lean_dec(v___x_355_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_a_374_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
else
{
lean_object* v_a_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_389_; 
lean_dec(v___x_348_);
lean_dec_ref(v_fvars_332_);
lean_dec(v_mvarId_329_);
lean_dec_ref(v_type_327_);
lean_dec(v___x_323_);
v_a_382_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_389_ == 0)
{
v___x_384_ = v___x_350_;
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_a_382_);
lean_dec(v___x_350_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_a_382_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
else
{
lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_397_; 
lean_dec_ref(v_fvars_332_);
lean_dec(v_mvarId_329_);
lean_dec_ref(v_type_327_);
lean_dec_ref(v_localInstances_326_);
lean_dec_ref(v_lctx_325_);
lean_dec(v___x_323_);
v_a_390_ = lean_ctor_get(v___x_346_, 0);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_397_ == 0)
{
v___x_392_ = v___x_346_;
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_dec(v___x_346_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_395_; 
if (v_isShared_393_ == 0)
{
v___x_395_ = v___x_392_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_a_390_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
else
{
lean_object* v_a_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_405_; 
lean_dec_ref(v_fvars_332_);
lean_dec_ref(v_localInsts_331_);
lean_dec_ref(v_lctx_330_);
lean_dec(v_mvarId_329_);
lean_dec_ref(v_type_327_);
lean_dec_ref(v_localInstances_326_);
lean_dec_ref(v_lctx_325_);
lean_dec(v_userName_324_);
lean_dec(v___x_323_);
v_a_398_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_405_ == 0)
{
v___x_400_ = v___x_343_;
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_a_398_);
lean_dec(v___x_343_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_403_; 
if (v_isShared_401_ == 0)
{
v___x_403_ = v___x_400_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_a_398_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
lean_dec_ref(v_type_333_);
lean_dec_ref(v_fvars_332_);
lean_dec_ref(v_localInsts_331_);
lean_dec_ref(v_lctx_330_);
lean_dec_ref(v_type_327_);
lean_dec_ref(v_localInstances_326_);
lean_dec_ref(v_lctx_325_);
lean_dec(v_userName_324_);
v___x_406_ = lean_mk_empty_array_with_capacity(v___x_323_);
lean_dec(v___x_323_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v_mvarId_329_);
v___x_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed(lean_object** _args){
lean_object* v___x_409_ = _args[0];
lean_object* v_userName_410_ = _args[1];
lean_object* v_lctx_411_ = _args[2];
lean_object* v_localInstances_412_ = _args[3];
lean_object* v_type_413_ = _args[4];
lean_object* v_max_414_ = _args[5];
lean_object* v_mvarId_415_ = _args[6];
lean_object* v_lctx_416_ = _args[7];
lean_object* v_localInsts_417_ = _args[8];
lean_object* v_fvars_418_ = _args[9];
lean_object* v_type_419_ = _args[10];
lean_object* v___y_420_ = _args[11];
lean_object* v___y_421_ = _args[12];
lean_object* v___y_422_ = _args[13];
lean_object* v___y_423_ = _args[14];
lean_object* v___y_424_ = _args[15];
lean_object* v___y_425_ = _args[16];
lean_object* v___y_426_ = _args[17];
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2(v___x_409_, v_userName_410_, v_lctx_411_, v_localInstances_412_, v_type_413_, v_max_414_, v_mvarId_415_, v_lctx_416_, v_localInsts_417_, v_fvars_418_, v_type_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v_max_414_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(lean_object* v_localInsts_428_, lean_object* v_fvar_429_, lean_object* v_type_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_Meta_Sym_isClass_x3f(v_type_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
if (lean_obj_tag(v___x_436_) == 0)
{
lean_object* v_a_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_450_; 
v_a_437_ = lean_ctor_get(v___x_436_, 0);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_450_ == 0)
{
v___x_439_ = v___x_436_;
v_isShared_440_ = v_isSharedCheck_450_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_a_437_);
lean_dec(v___x_436_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_450_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
if (lean_obj_tag(v_a_437_) == 1)
{
lean_object* v_val_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_445_; 
v_val_441_ = lean_ctor_get(v_a_437_, 0);
lean_inc(v_val_441_);
lean_dec_ref_known(v_a_437_, 1);
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v_val_441_);
lean_ctor_set(v___x_442_, 1, v_fvar_429_);
v___x_443_ = lean_array_push(v_localInsts_428_, v___x_442_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 0, v___x_443_);
v___x_445_ = v___x_439_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_443_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
else
{
lean_object* v___x_448_; 
lean_dec(v_a_437_);
lean_dec_ref(v_fvar_429_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 0, v_localInsts_428_);
v___x_448_ = v___x_439_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_localInsts_428_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
}
else
{
lean_object* v_a_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_458_; 
lean_dec_ref(v_fvar_429_);
lean_dec_ref(v_localInsts_428_);
v_a_451_ = lean_ctor_get(v___x_436_, 0);
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_458_ == 0)
{
v___x_453_ = v___x_436_;
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_a_451_);
lean_dec(v___x_436_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_456_; 
if (v_isShared_454_ == 0)
{
v___x_456_ = v___x_453_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_a_451_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1___boxed(lean_object* v_localInsts_459_, lean_object* v_fvar_460_, lean_object* v_type_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__1(v_localInsts_459_, v_fvar_460_, v_type_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(lean_object* v_names_468_, uint8_t v_hygienic_469_, lean_object* v_lctx_470_, lean_object* v_binderName_471_, lean_object* v_i_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = lean_array_get_size(v_names_468_);
v___x_479_ = lean_nat_dec_lt(v_i_472_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
v___x_480_ = l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_470_, v_binderName_471_, v_hygienic_469_, v___y_475_, v___y_476_);
return v___x_480_;
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; 
lean_dec(v_binderName_471_);
v___x_481_ = lean_array_fget_borrowed(v_names_468_, v_i_472_);
lean_inc(v___x_481_);
v___x_482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed(lean_object* v_names_483_, lean_object* v_hygienic_484_, lean_object* v_lctx_485_, lean_object* v_binderName_486_, lean_object* v_i_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
uint8_t v_hygienic_boxed_493_; lean_object* v_res_494_; 
v_hygienic_boxed_493_ = lean_unbox(v_hygienic_484_);
v_res_494_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0(v_names_483_, v_hygienic_boxed_493_, v_lctx_485_, v_binderName_486_, v_i_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec(v_i_487_);
lean_dec_ref(v_lctx_485_);
lean_dec_ref(v_names_483_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(lean_object* v___y_495_){
_start:
{
lean_object* v___x_497_; lean_object* v_ngen_498_; lean_object* v_namePrefix_499_; lean_object* v_idx_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_530_; 
v___x_497_ = lean_st_ref_get(v___y_495_);
v_ngen_498_ = lean_ctor_get(v___x_497_, 2);
lean_inc_ref(v_ngen_498_);
lean_dec(v___x_497_);
v_namePrefix_499_ = lean_ctor_get(v_ngen_498_, 0);
v_idx_500_ = lean_ctor_get(v_ngen_498_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_ngen_498_);
if (v_isSharedCheck_530_ == 0)
{
v___x_502_ = v_ngen_498_;
v_isShared_503_ = v_isSharedCheck_530_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_idx_500_);
lean_inc(v_namePrefix_499_);
lean_dec(v_ngen_498_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_530_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v_r_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_508_; 
lean_inc(v_idx_500_);
lean_inc(v_namePrefix_499_);
v_r_504_ = l_Lean_Name_num___override(v_namePrefix_499_, v_idx_500_);
v___x_505_ = lean_unsigned_to_nat(1u);
v___x_506_ = lean_nat_add(v_idx_500_, v___x_505_);
lean_dec(v_idx_500_);
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 1, v___x_506_);
v___x_508_ = v___x_502_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_namePrefix_499_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_506_);
v___x_508_ = v_reuseFailAlloc_529_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; lean_object* v_env_510_; lean_object* v_nextMacroScope_511_; lean_object* v_auxDeclNGen_512_; lean_object* v_traceState_513_; lean_object* v_cache_514_; lean_object* v_recordedDeps_515_; lean_object* v_messages_516_; lean_object* v_infoState_517_; lean_object* v_snapshotTasks_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_527_; 
v___x_509_ = lean_st_ref_take(v___y_495_);
v_env_510_ = lean_ctor_get(v___x_509_, 0);
v_nextMacroScope_511_ = lean_ctor_get(v___x_509_, 1);
v_auxDeclNGen_512_ = lean_ctor_get(v___x_509_, 3);
v_traceState_513_ = lean_ctor_get(v___x_509_, 4);
v_cache_514_ = lean_ctor_get(v___x_509_, 5);
v_recordedDeps_515_ = lean_ctor_get(v___x_509_, 6);
v_messages_516_ = lean_ctor_get(v___x_509_, 7);
v_infoState_517_ = lean_ctor_get(v___x_509_, 8);
v_snapshotTasks_518_ = lean_ctor_get(v___x_509_, 9);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; 
v_unused_528_ = lean_ctor_get(v___x_509_, 2);
lean_dec(v_unused_528_);
v___x_520_ = v___x_509_;
v_isShared_521_ = v_isSharedCheck_527_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_snapshotTasks_518_);
lean_inc(v_infoState_517_);
lean_inc(v_messages_516_);
lean_inc(v_recordedDeps_515_);
lean_inc(v_cache_514_);
lean_inc(v_traceState_513_);
lean_inc(v_auxDeclNGen_512_);
lean_inc(v_nextMacroScope_511_);
lean_inc(v_env_510_);
lean_dec(v___x_509_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_527_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_523_; 
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 2, v___x_508_);
v___x_523_ = v___x_520_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_env_510_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_nextMacroScope_511_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_auxDeclNGen_512_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v_traceState_513_);
lean_ctor_set(v_reuseFailAlloc_526_, 5, v_cache_514_);
lean_ctor_set(v_reuseFailAlloc_526_, 6, v_recordedDeps_515_);
lean_ctor_set(v_reuseFailAlloc_526_, 7, v_messages_516_);
lean_ctor_set(v_reuseFailAlloc_526_, 8, v_infoState_517_);
lean_ctor_set(v_reuseFailAlloc_526_, 9, v_snapshotTasks_518_);
v___x_523_ = v_reuseFailAlloc_526_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_st_ref_put(v___y_495_, v___x_523_);
v___x_525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_525_, 0, v_r_504_);
return v___x_525_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg___boxed(lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_531_);
lean_dec(v___y_531_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v___x_541_; lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_549_; 
v___x_541_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_539_);
v_a_542_ = lean_ctor_get(v___x_541_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_541_);
if (v_isSharedCheck_549_ == 0)
{
v___x_544_ = v___x_541_;
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___x_541_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_a_542_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1___boxed(lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(size_t v_sz_558_, size_t v_i_559_, lean_object* v_bs_560_){
_start:
{
uint8_t v___x_561_; 
v___x_561_ = lean_usize_dec_lt(v_i_559_, v_sz_558_);
if (v___x_561_ == 0)
{
return v_bs_560_;
}
else
{
lean_object* v_v_562_; lean_object* v___x_563_; lean_object* v_bs_x27_564_; lean_object* v___x_565_; size_t v___x_566_; size_t v___x_567_; lean_object* v___x_568_; 
v_v_562_ = lean_array_uget(v_bs_560_, v_i_559_);
v___x_563_ = lean_unsigned_to_nat(0u);
v_bs_x27_564_ = lean_array_uset(v_bs_560_, v_i_559_, v___x_563_);
v___x_565_ = l_Lean_mkFVar(v_v_562_);
v___x_566_ = ((size_t)1ULL);
v___x_567_ = lean_usize_add(v_i_559_, v___x_566_);
v___x_568_ = lean_array_uset(v_bs_x27_564_, v_i_559_, v___x_565_);
v_i_559_ = v___x_567_;
v_bs_560_ = v___x_568_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0___boxed(lean_object* v_sz_570_, lean_object* v_i_571_, lean_object* v_bs_572_){
_start:
{
size_t v_sz_boxed_573_; size_t v_i_boxed_574_; lean_object* v_res_575_; 
v_sz_boxed_573_ = lean_unbox_usize(v_sz_570_);
lean_dec(v_sz_570_);
v_i_boxed_574_ = lean_unbox_usize(v_i_571_);
lean_dec(v_i_571_);
v_res_575_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(v_sz_boxed_573_, v_i_boxed_574_, v_bs_572_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(lean_object* v_mvarId_581_, lean_object* v_max_582_, lean_object* v_names_583_, uint8_t v_hygienic_584_, lean_object* v_finalize_585_, lean_object* v_mkName_586_, lean_object* v_updateLocalInsts_587_, lean_object* v_i_588_, lean_object* v_lctx_589_, lean_object* v_localInsts_590_, lean_object* v_fvars_591_, lean_object* v_type_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
lean_object* v_mvarId_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; uint8_t v___x_641_; 
v___x_641_ = lean_nat_dec_le(v_max_582_, v_i_588_);
if (v___x_641_ == 0)
{
switch(lean_obj_tag(v_type_592_))
{
case 10:
{
lean_object* v_expr_642_; 
v_expr_642_ = lean_ctor_get(v_type_592_, 1);
lean_inc_ref(v_expr_642_);
lean_dec_ref_known(v_type_592_, 2);
v_type_592_ = v_expr_642_;
goto _start;
}
case 7:
{
lean_object* v_binderName_644_; lean_object* v_binderType_645_; lean_object* v_body_646_; uint8_t v_binderInfo_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v_binderName_644_ = lean_ctor_get(v_type_592_, 0);
lean_inc(v_binderName_644_);
v_binderType_645_ = lean_ctor_get(v_type_592_, 1);
lean_inc_ref(v_binderType_645_);
v_body_646_ = lean_ctor_get(v_type_592_, 2);
lean_inc_ref(v_body_646_);
v_binderInfo_647_ = lean_ctor_get_uint8(v_type_592_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_592_, 3);
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = lean_array_get_size(v_fvars_591_);
lean_inc_ref(v_fvars_591_);
v___x_650_ = l_Lean_Meta_Sym_instantiateRevRangeS(v_binderType_645_, v___x_648_, v___x_649_, v_fvars_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_650_) == 0)
{
lean_object* v_a_651_; lean_object* v___x_652_; 
v_a_651_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_a_651_);
lean_dec_ref_known(v___x_650_, 1);
v___x_652_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; lean_object* v___x_654_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_652_, 1);
lean_inc_ref(v_mkName_586_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_i_588_);
lean_inc_ref(v_lctx_589_);
v___x_654_ = lean_apply_8(v_mkName_586_, v_lctx_589_, v_binderName_644_, v_i_588_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
if (lean_obj_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; uint8_t v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_654_, 1);
v___x_656_ = l_Lean_LocalDeclKind_ofBinderName(v_a_655_);
lean_inc(v_a_651_);
lean_inc(v_a_653_);
v___x_657_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_589_, v_a_653_, v_a_655_, v_a_651_, v_binderInfo_647_, v___x_656_);
v___x_658_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_a_653_, v_a_594_);
if (lean_obj_tag(v___x_658_) == 0)
{
lean_object* v_a_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v_a_659_ = lean_ctor_get(v___x_658_, 0);
lean_inc_n(v_a_659_, 2);
lean_dec_ref_known(v___x_658_, 1);
v___x_660_ = lean_array_push(v_fvars_591_, v_a_659_);
lean_inc_ref(v_updateLocalInsts_587_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
v___x_661_ = lean_apply_8(v_updateLocalInsts_587_, v_localInsts_590_, v_a_659_, v_a_651_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
if (lean_obj_tag(v___x_661_) == 0)
{
lean_object* v_a_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v_a_662_ = lean_ctor_get(v___x_661_, 0);
lean_inc(v_a_662_);
lean_dec_ref_known(v___x_661_, 1);
v___x_663_ = lean_unsigned_to_nat(1u);
v___x_664_ = lean_nat_add(v_i_588_, v___x_663_);
lean_dec(v_i_588_);
v_i_588_ = v___x_664_;
v_lctx_589_ = v___x_657_;
v_localInsts_590_ = v_a_662_;
v_fvars_591_ = v___x_660_;
v_type_592_ = v_body_646_;
goto _start;
}
else
{
lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_673_; 
lean_dec_ref(v___x_660_);
lean_dec_ref(v___x_657_);
lean_dec_ref(v_body_646_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_666_ = lean_ctor_get(v___x_661_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_673_ == 0)
{
v___x_668_ = v___x_661_;
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_dec(v___x_661_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_669_ == 0)
{
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_a_666_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
else
{
lean_object* v_a_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_681_; 
lean_dec_ref(v___x_657_);
lean_dec(v_a_651_);
lean_dec_ref(v_body_646_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_674_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_681_ == 0)
{
v___x_676_ = v___x_658_;
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_a_674_);
lean_dec(v___x_658_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_a_674_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
else
{
lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_689_; 
lean_dec(v_a_653_);
lean_dec(v_a_651_);
lean_dec_ref(v_body_646_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_682_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_689_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_689_ == 0)
{
v___x_684_ = v___x_654_;
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_dec(v___x_654_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_687_; 
if (v_isShared_685_ == 0)
{
v___x_687_ = v___x_684_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v_a_682_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
}
else
{
lean_object* v_a_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_697_; 
lean_dec(v_a_651_);
lean_dec_ref(v_body_646_);
lean_dec(v_binderName_644_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_690_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_697_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_697_ == 0)
{
v___x_692_ = v___x_652_;
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_a_690_);
lean_dec(v___x_652_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_a_690_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
else
{
lean_object* v_a_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_705_; 
lean_dec_ref(v_body_646_);
lean_dec(v_binderName_644_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_698_ = lean_ctor_get(v___x_650_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v___x_650_);
if (v_isSharedCheck_705_ == 0)
{
v___x_700_ = v___x_650_;
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_a_698_);
lean_dec(v___x_650_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_703_; 
if (v_isShared_701_ == 0)
{
v___x_703_ = v___x_700_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_a_698_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
case 8:
{
lean_object* v_declName_706_; lean_object* v_type_707_; lean_object* v_value_708_; lean_object* v_body_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v_declName_706_ = lean_ctor_get(v_type_592_, 0);
lean_inc(v_declName_706_);
v_type_707_ = lean_ctor_get(v_type_592_, 1);
lean_inc_ref(v_type_707_);
v_value_708_ = lean_ctor_get(v_type_592_, 2);
lean_inc_ref(v_value_708_);
v_body_709_ = lean_ctor_get(v_type_592_, 3);
lean_inc_ref(v_body_709_);
lean_dec_ref_known(v_type_592_, 4);
v___x_710_ = lean_unsigned_to_nat(0u);
v___x_711_ = lean_array_get_size(v_fvars_591_);
lean_inc_ref(v_fvars_591_);
v___x_712_ = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_707_, v___x_710_, v___x_711_, v_fvars_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_712_) == 0)
{
lean_object* v_a_713_; lean_object* v___x_714_; 
v_a_713_ = lean_ctor_get(v___x_712_, 0);
lean_inc(v_a_713_);
lean_dec_ref_known(v___x_712_, 1);
lean_inc_ref(v_fvars_591_);
v___x_714_ = l_Lean_Meta_Sym_instantiateRevRangeS(v_value_708_, v___x_710_, v___x_711_, v_fvars_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_714_) == 0)
{
lean_object* v_a_715_; lean_object* v___x_716_; 
v_a_715_ = lean_ctor_get(v___x_714_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v___x_714_, 1);
v___x_716_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1(v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_718_; 
v_a_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc(v_a_717_);
lean_dec_ref_known(v___x_716_, 1);
lean_inc_ref(v_mkName_586_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_i_588_);
lean_inc_ref(v_lctx_589_);
v___x_718_ = lean_apply_8(v_mkName_586_, v_lctx_589_, v_declName_706_, v_i_588_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
if (lean_obj_tag(v___x_718_) == 0)
{
lean_object* v_a_719_; uint8_t v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v_a_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_719_);
lean_dec_ref_known(v___x_718_, 1);
v___x_720_ = l_Lean_LocalDeclKind_ofBinderName(v_a_719_);
lean_inc(v_a_713_);
lean_inc(v_a_717_);
v___x_721_ = l_Lean_LocalContext_mkLetDecl(v_lctx_589_, v_a_717_, v_a_719_, v_a_713_, v_a_715_, v___x_641_, v___x_720_);
v___x_722_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__2___redArg(v_a_717_, v_a_594_);
if (lean_obj_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
lean_inc_n(v_a_723_, 2);
lean_dec_ref_known(v___x_722_, 1);
v___x_724_ = lean_array_push(v_fvars_591_, v_a_723_);
lean_inc_ref(v_updateLocalInsts_587_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
v___x_725_ = lean_apply_8(v_updateLocalInsts_587_, v_localInsts_590_, v_a_723_, v_a_713_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
if (lean_obj_tag(v___x_725_) == 0)
{
lean_object* v_a_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v_a_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc(v_a_726_);
lean_dec_ref_known(v___x_725_, 1);
v___x_727_ = lean_unsigned_to_nat(1u);
v___x_728_ = lean_nat_add(v_i_588_, v___x_727_);
lean_dec(v_i_588_);
v_i_588_ = v___x_728_;
v_lctx_589_ = v___x_721_;
v_localInsts_590_ = v_a_726_;
v_fvars_591_ = v___x_724_;
v_type_592_ = v_body_709_;
goto _start;
}
else
{
lean_object* v_a_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_737_; 
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_721_);
lean_dec_ref(v_body_709_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_730_ = lean_ctor_get(v___x_725_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_737_ == 0)
{
v___x_732_ = v___x_725_;
v_isShared_733_ = v_isSharedCheck_737_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_a_730_);
lean_dec(v___x_725_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_737_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_735_; 
if (v_isShared_733_ == 0)
{
v___x_735_ = v___x_732_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_a_730_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
}
else
{
lean_object* v_a_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_745_; 
lean_dec_ref(v___x_721_);
lean_dec(v_a_713_);
lean_dec_ref(v_body_709_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_738_ = lean_ctor_get(v___x_722_, 0);
v_isSharedCheck_745_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_745_ == 0)
{
v___x_740_ = v___x_722_;
v_isShared_741_ = v_isSharedCheck_745_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_a_738_);
lean_dec(v___x_722_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_745_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_743_; 
if (v_isShared_741_ == 0)
{
v___x_743_ = v___x_740_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v_a_738_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
}
}
}
}
else
{
lean_object* v_a_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_753_; 
lean_dec(v_a_717_);
lean_dec(v_a_715_);
lean_dec(v_a_713_);
lean_dec_ref(v_body_709_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_746_ = lean_ctor_get(v___x_718_, 0);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_718_);
if (v_isSharedCheck_753_ == 0)
{
v___x_748_ = v___x_718_;
v_isShared_749_ = v_isSharedCheck_753_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_a_746_);
lean_dec(v___x_718_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_753_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_751_; 
if (v_isShared_749_ == 0)
{
v___x_751_ = v___x_748_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_a_746_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
}
else
{
lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_761_; 
lean_dec(v_a_715_);
lean_dec(v_a_713_);
lean_dec_ref(v_body_709_);
lean_dec(v_declName_706_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_754_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_761_ == 0)
{
v___x_756_ = v___x_716_;
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_dec(v___x_716_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_a_754_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
}
else
{
lean_object* v_a_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_769_; 
lean_dec(v_a_713_);
lean_dec_ref(v_body_709_);
lean_dec(v_declName_706_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_762_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_769_ == 0)
{
v___x_764_ = v___x_714_;
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_a_762_);
lean_dec(v___x_714_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_767_; 
if (v_isShared_765_ == 0)
{
v___x_767_ = v___x_764_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_a_762_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
else
{
lean_object* v_a_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_777_; 
lean_dec_ref(v_body_709_);
lean_dec_ref(v_value_708_);
lean_dec(v_declName_706_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_770_ = lean_ctor_get(v___x_712_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_712_);
if (v_isSharedCheck_777_ == 0)
{
v___x_772_ = v___x_712_;
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_a_770_);
lean_dec(v___x_712_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_775_; 
if (v_isShared_773_ == 0)
{
v___x_775_ = v___x_772_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_a_770_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
default: 
{
lean_object* v___x_778_; uint8_t v___x_779_; 
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
v___x_778_ = l_Lean_Expr_getAppFn(v_type_592_);
v___x_779_ = l_Lean_Expr_isMVar(v___x_778_);
lean_dec_ref(v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; 
lean_dec(v_i_588_);
lean_dec(v_mvarId_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
v___x_780_ = lean_apply_11(v_finalize_585_, v_lctx_589_, v_localInsts_590_, v_fvars_591_, v_type_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
return v___x_780_;
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_781_ = lean_unsigned_to_nat(0u);
v___x_782_ = lean_array_get_size(v_fvars_591_);
lean_inc_ref(v_fvars_591_);
lean_inc_ref(v_type_592_);
v___x_783_ = l_Lean_Meta_Sym_instantiateRevRangeS(v_type_592_, v___x_781_, v___x_782_, v_fvars_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
if (lean_obj_tag(v___x_783_) == 0)
{
lean_object* v_a_784_; lean_object* v___x_785_; 
v_a_784_ = lean_ctor_get(v___x_783_, 0);
lean_inc(v_a_784_);
lean_dec_ref_known(v___x_783_, 1);
v___x_785_ = l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(v_a_784_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
lean_dec(v_a_784_);
if (lean_obj_tag(v___x_785_) == 0)
{
lean_object* v_a_786_; 
v_a_786_ = lean_ctor_get(v___x_785_, 0);
lean_inc(v_a_786_);
lean_dec_ref_known(v___x_785_, 1);
if (lean_obj_tag(v_a_786_) == 1)
{
lean_object* v_val_787_; uint8_t v___x_788_; 
lean_dec_ref(v_type_592_);
v_val_787_ = lean_ctor_get(v_a_786_, 0);
lean_inc(v_val_787_);
lean_dec_ref_known(v_a_786_, 1);
v___x_788_ = lean_nat_dec_eq(v___x_782_, v___x_781_);
if (v___x_788_ == 0)
{
lean_object* v___x_789_; 
lean_dec(v_mvarId_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
lean_inc_ref(v_fvars_591_);
v___x_789_ = lean_apply_11(v_finalize_585_, v_lctx_589_, v_localInsts_590_, v_fvars_591_, v_val_787_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
if (lean_obj_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v_snd_791_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_790_);
lean_dec_ref_known(v___x_789_, 1);
v_snd_791_ = lean_ctor_get(v_a_790_, 1);
lean_inc(v_snd_791_);
lean_dec(v_a_790_);
v_mvarId_601_ = v_snd_791_;
v___y_602_ = v_a_593_;
v___y_603_ = v_a_594_;
v___y_604_ = v_a_595_;
v___y_605_ = v_a_596_;
v___y_606_ = v_a_597_;
v___y_607_ = v_a_598_;
goto v___jp_600_;
}
else
{
lean_dec_ref(v_fvars_591_);
lean_dec(v_i_588_);
return v___x_789_;
}
}
else
{
lean_object* v___x_792_; 
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec_ref(v_finalize_585_);
lean_inc(v_mvarId_581_);
v___x_792_ = l_Lean_MVarId_setType___redArg(v_mvarId_581_, v_val_787_, v_a_596_);
if (lean_obj_tag(v___x_792_) == 0)
{
lean_dec_ref_known(v___x_792_, 1);
v_mvarId_601_ = v_mvarId_581_;
v___y_602_ = v_a_593_;
v___y_603_ = v_a_594_;
v___y_604_ = v_a_595_;
v___y_605_ = v_a_596_;
v___y_606_ = v_a_597_;
v___y_607_ = v_a_598_;
goto v___jp_600_;
}
else
{
lean_object* v_a_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_800_; 
lean_dec_ref(v_fvars_591_);
lean_dec(v_i_588_);
lean_dec(v_mvarId_581_);
v_a_793_ = lean_ctor_get(v___x_792_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_792_);
if (v_isSharedCheck_800_ == 0)
{
v___x_795_ = v___x_792_;
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_a_793_);
lean_dec(v___x_792_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_798_; 
if (v_isShared_796_ == 0)
{
v___x_798_ = v___x_795_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_a_793_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
}
else
{
lean_object* v___x_801_; 
lean_dec(v_a_786_);
lean_dec(v_i_588_);
lean_dec(v_mvarId_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
v___x_801_ = lean_apply_11(v_finalize_585_, v_lctx_589_, v_localInsts_590_, v_fvars_591_, v_type_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
return v___x_801_;
}
}
else
{
lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
lean_dec_ref(v_type_592_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_802_ = lean_ctor_get(v___x_785_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_785_);
if (v_isSharedCheck_809_ == 0)
{
v___x_804_ = v___x_785_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_785_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_a_802_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_817_; 
lean_dec_ref(v_type_592_);
lean_dec_ref(v_fvars_591_);
lean_dec_ref(v_localInsts_590_);
lean_dec_ref(v_lctx_589_);
lean_dec(v_i_588_);
lean_dec_ref(v_finalize_585_);
lean_dec(v_mvarId_581_);
v_a_810_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_817_ == 0)
{
v___x_812_ = v___x_783_;
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_783_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_a_810_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_818_; 
lean_dec(v_i_588_);
lean_dec_ref(v_updateLocalInsts_587_);
lean_dec_ref(v_mkName_586_);
lean_dec(v_mvarId_581_);
lean_inc(v_a_598_);
lean_inc_ref(v_a_597_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
v___x_818_ = lean_apply_11(v_finalize_585_, v_lctx_589_, v_localInsts_590_, v_fvars_591_, v_type_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, lean_box(0));
return v___x_818_;
}
v___jp_600_:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_608_ = lean_nat_sub(v_max_582_, v_i_588_);
v___x_609_ = lean_array_get_size(v_names_583_);
v___x_610_ = l_Array_extract___redArg(v_names_583_, v_i_588_, v___x_609_);
v___x_611_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_601_, v___x_608_, v___x_610_, v_hygienic_584_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
if (lean_obj_tag(v___x_611_) == 0)
{
lean_object* v_a_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_632_; 
v_a_612_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_632_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_632_ == 0)
{
v___x_614_ = v___x_611_;
v_isShared_615_ = v_isSharedCheck_632_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_a_612_);
lean_dec(v___x_611_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_632_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v_fst_616_; lean_object* v_snd_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_631_; 
v_fst_616_ = lean_ctor_get(v_a_612_, 0);
v_snd_617_ = lean_ctor_get(v_a_612_, 1);
v_isSharedCheck_631_ = !lean_is_exclusive(v_a_612_);
if (v_isSharedCheck_631_ == 0)
{
v___x_619_ = v_a_612_;
v_isShared_620_ = v_isSharedCheck_631_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_snd_617_);
lean_inc(v_fst_616_);
lean_dec(v_a_612_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_631_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
size_t v_sz_621_; size_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_626_; 
v_sz_621_ = lean_array_size(v_fst_616_);
v___x_622_ = ((size_t)0ULL);
v___x_623_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__0(v_sz_621_, v___x_622_, v_fst_616_);
v___x_624_ = l_Array_append___redArg(v_fvars_591_, v___x_623_);
lean_dec_ref(v___x_623_);
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 0, v___x_624_);
v___x_626_ = v___x_619_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_snd_617_);
v___x_626_ = v_reuseFailAlloc_630_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_628_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v___x_626_);
v___x_628_ = v___x_614_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
}
else
{
lean_object* v_a_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_640_; 
lean_dec_ref(v_fvars_591_);
v_a_633_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_640_ == 0)
{
v___x_635_ = v___x_611_;
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_a_633_);
lean_dec(v___x_611_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_638_; 
if (v_isShared_636_ == 0)
{
v___x_638_ = v___x_635_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_a_633_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(lean_object* v_mvarId_819_, lean_object* v_max_820_, lean_object* v_names_821_, uint8_t v_hygienic_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_830_ = lean_unsigned_to_nat(0u);
v___x_831_ = lean_nat_dec_eq(v_max_820_, v___x_830_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; lean_object* v___f_833_; lean_object* v___f_834_; lean_object* v___x_835_; 
v___x_832_ = lean_box(v_hygienic_822_);
lean_inc_ref(v_names_821_);
v___f_833_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__0___boxed), 10, 2);
lean_closure_set(v___f_833_, 0, v_names_821_);
lean_closure_set(v___f_833_, 1, v___x_832_);
v___f_834_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__0));
lean_inc(v_mvarId_819_);
v___x_835_ = l_Lean_MVarId_getDecl(v_mvarId_819_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
if (lean_obj_tag(v___x_835_) == 0)
{
lean_object* v_a_836_; lean_object* v_userName_837_; lean_object* v_lctx_838_; lean_object* v_type_839_; lean_object* v_localInstances_840_; lean_object* v___f_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v_a_836_ = lean_ctor_get(v___x_835_, 0);
lean_inc(v_a_836_);
lean_dec_ref_known(v___x_835_, 1);
v_userName_837_ = lean_ctor_get(v_a_836_, 0);
lean_inc(v_userName_837_);
v_lctx_838_ = lean_ctor_get(v_a_836_, 1);
lean_inc_ref_n(v_lctx_838_, 2);
v_type_839_ = lean_ctor_get(v_a_836_, 2);
lean_inc_ref_n(v_type_839_, 2);
v_localInstances_840_ = lean_ctor_get(v_a_836_, 4);
lean_inc_ref_n(v_localInstances_840_, 2);
lean_dec(v_a_836_);
lean_inc(v_mvarId_819_);
lean_inc(v_max_820_);
v___f_841_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___lam__2___boxed), 18, 7);
lean_closure_set(v___f_841_, 0, v___x_830_);
lean_closure_set(v___f_841_, 1, v_userName_837_);
lean_closure_set(v___f_841_, 2, v_lctx_838_);
lean_closure_set(v___f_841_, 3, v_localInstances_840_);
lean_closure_set(v___f_841_, 4, v_type_839_);
lean_closure_set(v___f_841_, 5, v_max_820_);
lean_closure_set(v___f_841_, 6, v_mvarId_819_);
v___x_842_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__1));
v___x_843_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(v_mvarId_819_, v_max_820_, v_names_821_, v_hygienic_822_, v___f_841_, v___f_833_, v___f_834_, v___x_830_, v_lctx_838_, v_localInstances_840_, v___x_842_, v_type_839_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
lean_dec_ref(v_names_821_);
lean_dec(v_max_820_);
if (lean_obj_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_863_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_863_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_863_ == 0)
{
v___x_846_ = v___x_843_;
v_isShared_847_ = v_isSharedCheck_863_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_a_844_);
lean_dec(v___x_843_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_863_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v_fst_848_; lean_object* v_snd_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_862_; 
v_fst_848_ = lean_ctor_get(v_a_844_, 0);
v_snd_849_ = lean_ctor_get(v_a_844_, 1);
v_isSharedCheck_862_ = !lean_is_exclusive(v_a_844_);
if (v_isSharedCheck_862_ == 0)
{
v___x_851_ = v_a_844_;
v_isShared_852_ = v_isSharedCheck_862_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_snd_849_);
lean_inc(v_fst_848_);
lean_dec(v_a_844_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_862_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
size_t v_sz_853_; size_t v___x_854_; lean_object* v___x_855_; lean_object* v___x_857_; 
v_sz_853_ = lean_array_size(v_fst_848_);
v___x_854_ = ((size_t)0ULL);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__6(v_sz_853_, v___x_854_, v_fst_848_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 0, v___x_855_);
v___x_857_ = v___x_851_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v_snd_849_);
v___x_857_ = v_reuseFailAlloc_861_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_859_; 
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 0, v___x_857_);
v___x_859_ = v___x_846_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_857_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
}
else
{
lean_object* v_a_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_871_; 
v_a_864_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_871_ == 0)
{
v___x_866_ = v___x_843_;
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_a_864_);
lean_dec(v___x_843_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_869_; 
if (v_isShared_867_ == 0)
{
v___x_869_ = v___x_866_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_a_864_);
v___x_869_ = v_reuseFailAlloc_870_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
return v___x_869_;
}
}
}
}
else
{
lean_object* v_a_872_; lean_object* v___x_874_; uint8_t v_isShared_875_; uint8_t v_isSharedCheck_879_; 
lean_dec_ref(v___f_833_);
lean_dec_ref(v_names_821_);
lean_dec(v_max_820_);
lean_dec(v_mvarId_819_);
v_a_872_ = lean_ctor_get(v___x_835_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v___x_835_);
if (v_isSharedCheck_879_ == 0)
{
v___x_874_ = v___x_835_;
v_isShared_875_ = v_isSharedCheck_879_;
goto v_resetjp_873_;
}
else
{
lean_inc(v_a_872_);
lean_dec(v___x_835_);
v___x_874_ = lean_box(0);
v_isShared_875_ = v_isSharedCheck_879_;
goto v_resetjp_873_;
}
v_resetjp_873_:
{
lean_object* v___x_877_; 
if (v_isShared_875_ == 0)
{
v___x_877_ = v___x_874_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_a_872_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
lean_dec_ref(v_names_821_);
lean_dec(v_max_820_);
v___x_880_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
v___x_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
lean_ctor_set(v___x_881_, 1, v_mvarId_819_);
v___x_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___boxed(lean_object* v_mvarId_883_, lean_object* v_max_884_, lean_object* v_names_885_, lean_object* v_hygienic_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_){
_start:
{
uint8_t v_hygienic_boxed_894_; lean_object* v_res_895_; 
v_hygienic_boxed_894_ = lean_unbox(v_hygienic_886_);
v_res_895_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_883_, v_max_884_, v_names_885_, v_hygienic_boxed_894_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_);
lean_dec(v_a_892_);
lean_dec_ref(v_a_891_);
lean_dec(v_a_890_);
lean_dec_ref(v_a_889_);
lean_dec(v_a_888_);
lean_dec_ref(v_a_887_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit___boxed(lean_object** _args){
lean_object* v_mvarId_896_ = _args[0];
lean_object* v_max_897_ = _args[1];
lean_object* v_names_898_ = _args[2];
lean_object* v_hygienic_899_ = _args[3];
lean_object* v_finalize_900_ = _args[4];
lean_object* v_mkName_901_ = _args[5];
lean_object* v_updateLocalInsts_902_ = _args[6];
lean_object* v_i_903_ = _args[7];
lean_object* v_lctx_904_ = _args[8];
lean_object* v_localInsts_905_ = _args[9];
lean_object* v_fvars_906_ = _args[10];
lean_object* v_type_907_ = _args[11];
lean_object* v_a_908_ = _args[12];
lean_object* v_a_909_ = _args[13];
lean_object* v_a_910_ = _args[14];
lean_object* v_a_911_ = _args[15];
lean_object* v_a_912_ = _args[16];
lean_object* v_a_913_ = _args[17];
lean_object* v_a_914_ = _args[18];
_start:
{
uint8_t v_hygienic_boxed_915_; lean_object* v_res_916_; 
v_hygienic_boxed_915_ = lean_unbox(v_hygienic_899_);
v_res_916_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit(v_mvarId_896_, v_max_897_, v_names_898_, v_hygienic_boxed_915_, v_finalize_900_, v_mkName_901_, v_updateLocalInsts_902_, v_i_903_, v_lctx_904_, v_localInsts_905_, v_fvars_906_, v_type_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_);
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec_ref(v_names_898_);
lean_dec(v_max_897_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___redArg(v___y_922_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1___boxed(lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_visit_spec__1_spec__1(v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(lean_object* v_mvarId_933_, lean_object* v_fvars_934_, lean_object* v_mvarIdPending_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___redArg(v_mvarId_933_, v_fvars_934_, v_mvarIdPending_935_, v___y_937_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4___boxed(lean_object* v_mvarId_942_, lean_object* v_fvars_943_, lean_object* v_mvarIdPending_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4(v_mvarId_942_, v_fvars_943_, v_mvarIdPending_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_);
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(lean_object* v_mvarId_951_, lean_object* v_val_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___redArg(v_mvarId_951_, v_val_952_, v___y_954_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5___boxed(lean_object* v_mvarId_959_, lean_object* v_val_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__5(v_mvarId_959_, v_val_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5(lean_object* v_00_u03b2_967_, lean_object* v_x_968_, lean_object* v_x_969_, lean_object* v_x_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5___redArg(v_x_968_, v_x_969_, v_x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_972_, lean_object* v_x_973_, size_t v_x_974_, size_t v_x_975_, lean_object* v_x_976_, lean_object* v_x_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___redArg(v_x_973_, v_x_974_, v_x_975_, v_x_976_, v_x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, lean_object* v_x_981_, lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
size_t v_x_14353__boxed_985_; size_t v_x_14354__boxed_986_; lean_object* v_res_987_; 
v_x_14353__boxed_985_ = lean_unbox_usize(v_x_981_);
lean_dec(v_x_981_);
v_x_14354__boxed_986_ = lean_unbox_usize(v_x_982_);
lean_dec(v_x_982_);
v_res_987_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6(v_00_u03b2_979_, v_x_980_, v_x_14353__boxed_985_, v_x_14354__boxed_986_, v_x_983_, v_x_984_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9(lean_object* v_00_u03b2_988_, lean_object* v_n_989_, lean_object* v_k_990_, lean_object* v_v_991_){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9___redArg(v_n_989_, v_k_990_, v_v_991_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10(lean_object* v_00_u03b2_993_, size_t v_depth_994_, lean_object* v_keys_995_, lean_object* v_vals_996_, lean_object* v_heq_997_, lean_object* v_i_998_, lean_object* v_entries_999_){
_start:
{
lean_object* v___x_1000_; 
v___x_1000_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___redArg(v_depth_994_, v_keys_995_, v_vals_996_, v_i_998_, v_entries_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10___boxed(lean_object* v_00_u03b2_1001_, lean_object* v_depth_1002_, lean_object* v_keys_1003_, lean_object* v_vals_1004_, lean_object* v_heq_1005_, lean_object* v_i_1006_, lean_object* v_entries_1007_){
_start:
{
size_t v_depth_boxed_1008_; lean_object* v_res_1009_; 
v_depth_boxed_1008_ = lean_unbox_usize(v_depth_1002_);
lean_dec(v_depth_1002_);
v_res_1009_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__10(v_00_u03b2_1001_, v_depth_boxed_1008_, v_keys_1003_, v_vals_1004_, v_heq_1005_, v_i_1006_, v_entries_1007_);
lean_dec_ref(v_vals_1004_);
lean_dec_ref(v_keys_1003_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10(lean_object* v_00_u03b2_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignDelayedMVar___at___00__private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore_spec__4_spec__5_spec__6_spec__9_spec__10___redArg(v_x_1011_, v_x_1012_, v_x_1013_, v_x_1014_);
return v___x_1015_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_hugeNat(void){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_unsigned_to_nat(1000000u);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl(lean_object* v_x_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_obj_tag_nat(v_x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl___boxed(lean_object* v_x_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_Lean_Meta_Sym_IntrosResult_ctorIdx___impl(v_x_1019_);
lean_dec(v_x_1019_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(lean_object* v_t_1021_, lean_object* v_k_1022_){
_start:
{
if (lean_obj_tag(v_t_1021_) == 0)
{
return v_k_1022_;
}
else
{
lean_object* v_newDecls_1023_; lean_object* v_mvarId_1024_; lean_object* v___x_1025_; 
v_newDecls_1023_ = lean_ctor_get(v_t_1021_, 0);
lean_inc_ref(v_newDecls_1023_);
v_mvarId_1024_ = lean_ctor_get(v_t_1021_, 1);
lean_inc(v_mvarId_1024_);
lean_dec_ref_known(v_t_1021_, 2);
v___x_1025_ = lean_apply_2(v_k_1022_, v_newDecls_1023_, v_mvarId_1024_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim(lean_object* v_motive_1026_, lean_object* v_ctorIdx_1027_, lean_object* v_t_1028_, lean_object* v_h_1029_, lean_object* v_k_1030_){
_start:
{
lean_object* v___x_1031_; 
v___x_1031_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_1028_, v_k_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_ctorElim___boxed(lean_object* v_motive_1032_, lean_object* v_ctorIdx_1033_, lean_object* v_t_1034_, lean_object* v_h_1035_, lean_object* v_k_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_Lean_Meta_Sym_IntrosResult_ctorElim(v_motive_1032_, v_ctorIdx_1033_, v_t_1034_, v_h_1035_, v_k_1036_);
lean_dec(v_ctorIdx_1033_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim___redArg(lean_object* v_t_1038_, lean_object* v_failed_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_1038_, v_failed_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_failed_elim(lean_object* v_motive_1041_, lean_object* v_t_1042_, lean_object* v_h_1043_, lean_object* v_failed_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_1042_, v_failed_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim___redArg(lean_object* v_t_1046_, lean_object* v_goal_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_1046_, v_goal_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_IntrosResult_goal_elim(lean_object* v_motive_1049_, lean_object* v_t_1050_, lean_object* v_h_1051_, lean_object* v_goal_1052_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l_Lean_Meta_Sym_IntrosResult_ctorElim___redArg(v_t_1050_, v_goal_1052_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros(lean_object* v_mvarId_1054_, lean_object* v_names_1055_, uint8_t v_hygienic_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v_result_1065_; lean_object* v___x_1081_; lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1081_ = lean_array_get_size(v_names_1055_);
v___x_1082_ = lean_unsigned_to_nat(0u);
v___x_1083_ = lean_nat_dec_eq(v___x_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; 
v___x_1084_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_1054_, v___x_1081_, v_names_1055_, v_hygienic_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_);
if (lean_obj_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1084_, 1);
v_result_1065_ = v_a_1085_;
goto v___jp_1064_;
}
else
{
lean_object* v_a_1086_; lean_object* v___x_1088_; uint8_t v_isShared_1089_; uint8_t v_isSharedCheck_1093_; 
v_a_1086_ = lean_ctor_get(v___x_1084_, 0);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1088_ = v___x_1084_;
v_isShared_1089_ = v_isSharedCheck_1093_;
goto v_resetjp_1087_;
}
else
{
lean_inc(v_a_1086_);
lean_dec(v___x_1084_);
v___x_1088_ = lean_box(0);
v_isShared_1089_ = v_isSharedCheck_1093_;
goto v_resetjp_1087_;
}
v_resetjp_1087_:
{
lean_object* v___x_1091_; 
if (v_isShared_1089_ == 0)
{
v___x_1091_ = v___x_1088_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_a_1086_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
else
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
lean_dec_ref(v_names_1055_);
v___x_1094_ = lean_unsigned_to_nat(1000000u);
v___x_1095_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
v___x_1096_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_1054_, v___x_1094_, v___x_1095_, v_hygienic_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_);
if (lean_obj_tag(v___x_1096_) == 0)
{
lean_object* v_a_1097_; 
v_a_1097_ = lean_ctor_get(v___x_1096_, 0);
lean_inc(v_a_1097_);
lean_dec_ref_known(v___x_1096_, 1);
v_result_1065_ = v_a_1097_;
goto v___jp_1064_;
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1105_; 
v_a_1098_ = lean_ctor_get(v___x_1096_, 0);
v_isSharedCheck_1105_ = !lean_is_exclusive(v___x_1096_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1100_ = v___x_1096_;
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_a_1098_);
lean_dec(v___x_1096_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1103_; 
if (v_isShared_1101_ == 0)
{
v___x_1103_ = v___x_1100_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_a_1098_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
v___jp_1064_:
{
lean_object* v_fst_1066_; lean_object* v_snd_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1080_; 
v_fst_1066_ = lean_ctor_get(v_result_1065_, 0);
v_snd_1067_ = lean_ctor_get(v_result_1065_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_result_1065_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1069_ = v_result_1065_;
v_isShared_1070_ = v_isSharedCheck_1080_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_snd_1067_);
lean_inc(v_fst_1066_);
lean_dec(v_result_1065_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1080_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1071_ = lean_array_get_size(v_fst_1066_);
v___x_1072_ = lean_unsigned_to_nat(0u);
v___x_1073_ = lean_nat_dec_eq(v___x_1071_, v___x_1072_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1075_; 
if (v_isShared_1070_ == 0)
{
lean_ctor_set_tag(v___x_1069_, 1);
v___x_1075_ = v___x_1069_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_fst_1066_);
lean_ctor_set(v_reuseFailAlloc_1077_, 1, v_snd_1067_);
v___x_1075_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
return v___x_1076_;
}
}
else
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_del_object(v___x_1069_);
lean_dec(v_snd_1067_);
lean_dec(v_fst_1066_);
v___x_1078_ = lean_box(0);
v___x_1079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1078_);
return v___x_1079_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_intros___boxed(lean_object* v_mvarId_1106_, lean_object* v_names_1107_, lean_object* v_hygienic_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_){
_start:
{
uint8_t v_hygienic_boxed_1116_; lean_object* v_res_1117_; 
v_hygienic_boxed_1116_ = lean_unbox(v_hygienic_1108_);
v_res_1117_ = l_Lean_Meta_Sym_intros(v_mvarId_1106_, v_names_1107_, v_hygienic_boxed_1116_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
lean_dec(v_a_1112_);
lean_dec_ref(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN(lean_object* v_mvarId_1118_, lean_object* v_num_1119_, uint8_t v_hygienic_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = ((lean_object*)(l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore___closed__2));
lean_inc(v_num_1119_);
v___x_1129_ = l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore(v_mvarId_1118_, v_num_1119_, v___x_1128_, v_hygienic_1120_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_);
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1152_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1132_ = v___x_1129_;
v_isShared_1133_ = v_isSharedCheck_1152_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_dec(v___x_1129_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1152_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_fst_1134_; lean_object* v_snd_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1151_; 
v_fst_1134_ = lean_ctor_get(v_a_1130_, 0);
v_snd_1135_ = lean_ctor_get(v_a_1130_, 1);
v_isSharedCheck_1151_ = !lean_is_exclusive(v_a_1130_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1137_ = v_a_1130_;
v_isShared_1138_ = v_isSharedCheck_1151_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_snd_1135_);
lean_inc(v_fst_1134_);
lean_dec(v_a_1130_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1151_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_array_get_size(v_fst_1134_);
v___x_1140_ = lean_nat_dec_eq(v___x_1139_, v_num_1119_);
lean_dec(v_num_1119_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___x_1143_; 
lean_del_object(v___x_1137_);
lean_dec(v_snd_1135_);
lean_dec(v_fst_1134_);
v___x_1141_ = lean_box(0);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1141_);
v___x_1143_ = v___x_1132_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1141_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
else
{
lean_object* v___x_1146_; 
if (v_isShared_1138_ == 0)
{
lean_ctor_set_tag(v___x_1137_, 1);
v___x_1146_ = v___x_1137_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_fst_1134_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v_snd_1135_);
v___x_1146_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
lean_object* v___x_1148_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1146_);
v___x_1148_ = v___x_1132_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
}
}
}
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_dec(v_num_1119_);
v_a_1153_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1129_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1129_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_introN___boxed(lean_object* v_mvarId_1161_, lean_object* v_num_1162_, lean_object* v_hygienic_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_){
_start:
{
uint8_t v_hygienic_boxed_1171_; lean_object* v_res_1172_; 
v_hygienic_boxed_1171_ = lean_unbox(v_hygienic_1163_);
v_res_1172_ = l_Lean_Meta_Sym_introN(v_mvarId_1161_, v_num_1162_, v_hygienic_boxed_1171_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
lean_dec(v_a_1169_);
lean_dec_ref(v_a_1168_);
lean_dec(v_a_1167_);
lean_dec_ref(v_a_1166_);
lean_dec(v_a_1165_);
lean_dec_ref(v_a_1164_);
return v_res_1172_;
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
