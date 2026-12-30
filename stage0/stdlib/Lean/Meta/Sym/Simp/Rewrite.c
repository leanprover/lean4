// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Rewrite
// Imports: public import Lean.Meta.Sym.Simp.Simproc public import Lean.Meta.Sym.Simp.Theorems public import Lean.Meta.Sym.Simp.App public import Lean.Meta.Sym.Simp.Discharger import Lean.Meta.ACLt import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.InstantiateMVarsS import Init.Data.Range.Polymorphic.Iterators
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
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_instantiate_level_mvars(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Pattern_match_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevBetaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_acLt(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpOverApplied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Theorems_getMatchWithExtra(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Theorems_getFallbackMatchWithExtra(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorem_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorem_rewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue(lean_object* v_expr_1_, lean_object* v_pattern_2_, lean_object* v_us_3_, lean_object* v_args_4_){
_start:
{
if (lean_ptr_tag(v_expr_1_) == 4)
{
lean_object* v_us_9_; 
v_us_9_ = lean_ctor_get(v_expr_1_, 1);
if (lean_obj_tag(v_us_9_) == 0)
{
lean_object* v_declName_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v_declName_10_ = lean_ctor_get(v_expr_1_, 0);
lean_inc(v_declName_10_);
lean_dec_ref_known(v_expr_1_, 2);
v___x_11_ = l_Lean_mkConst(v_declName_10_, v_us_3_);
v___x_12_ = l_Lean_mkAppN(v___x_11_, v_args_4_);
return v___x_12_;
}
else
{
goto v___jp_5_;
}
}
else
{
goto v___jp_5_;
}
v___jp_5_:
{
lean_object* v_levelParams_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v_levelParams_6_ = lean_ctor_get(v_pattern_2_, 0);
v___x_7_ = l_Lean_Expr_instantiateLevelParams(v_expr_1_, v_levelParams_6_, v_us_3_);
lean_dec(v_us_3_);
lean_dec_ref(v_expr_1_);
v___x_8_ = l_Lean_mkAppN(v___x_7_, v_args_4_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue___boxed(lean_object* v_expr_13_, lean_object* v_pattern_14_, lean_object* v_us_15_, lean_object* v_args_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue(v_expr_13_, v_pattern_14_, v_us_15_, v_args_16_);
lean_dec_ref(v_args_16_);
lean_dec_ref(v_pattern_14_);
return v_res_17_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm(uint8_t v_perm_18_, lean_object* v_e_19_, lean_object* v_result_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
if (v_perm_18_ == 0)
{
uint8_t v___x_26_; uint8_t v_tag_27_; lean_object* v___x_28_; 
lean_dec_ref(v_result_20_);
lean_dec_ref(v_e_19_);
v___x_26_ = 1;
v_tag_27_ = 0;
v___x_28_ = lean_box(v___x_26_);
struct lean_results_1 _res = {v___x_28_, v_tag_27_};
return _res;
}
else
{
uint8_t v___x_29_; 
v___x_29_ = 2;
return l_Lean_Meta_acLt(v_result_20_, v_e_19_, v___x_29_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm___boxed(lean_object* v_perm_32_, lean_object* v_e_33_, lean_object* v_result_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
uint8_t v_perm_boxed_40_; lean_object* v_res_41_; 
v_perm_boxed_40_ = lean_unbox(v_perm_32_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm(v_perm_boxed_40_, v_e_33_, v_result_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg(lean_object* v_l_42_, lean_object* v___y_43_){
_start:
{
lean_object* v___x_45_; lean_object* v_mctx_46_; lean_object* v___x_47_; lean_object* v_fst_48_; lean_object* v_snd_49_; lean_object* v___x_50_; lean_object* v_cache_51_; lean_object* v_zetaDeltaFVarIds_52_; lean_object* v_postponed_53_; lean_object* v_diag_54_; lean_object* v___x_56_; uint8_t v_isShared_57_; uint8_t v_isSharedCheck_63_; 
v___x_45_ = lean_st_ref_get(v___y_43_);
v_mctx_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc_ref(v_mctx_46_);
lean_dec(v___x_45_);
v___x_47_ = lean_instantiate_level_mvars(v_mctx_46_, v_l_42_);
v_fst_48_ = lean_ctor_get(v___x_47_, 0);
lean_inc(v_fst_48_);
v_snd_49_ = lean_ctor_get(v___x_47_, 1);
lean_inc(v_snd_49_);
lean_dec_ref(v___x_47_);
v___x_50_ = lean_st_ref_take(v___y_43_);
v_cache_51_ = lean_ctor_get(v___x_50_, 1);
v_zetaDeltaFVarIds_52_ = lean_ctor_get(v___x_50_, 2);
v_postponed_53_ = lean_ctor_get(v___x_50_, 3);
v_diag_54_ = lean_ctor_get(v___x_50_, 4);
v_isSharedCheck_63_ = !lean_is_exclusive(v___x_50_);
if (v_isSharedCheck_63_ == 0)
{
lean_object* v_unused_64_; 
v_unused_64_ = lean_ctor_get(v___x_50_, 0);
lean_dec(v_unused_64_);
v___x_56_ = v___x_50_;
v_isShared_57_ = v_isSharedCheck_63_;
goto v_resetjp_55_;
}
else
{
lean_inc(v_diag_54_);
lean_inc(v_postponed_53_);
lean_inc(v_zetaDeltaFVarIds_52_);
lean_inc(v_cache_51_);
lean_dec(v___x_50_);
v___x_56_ = lean_box(0);
v_isShared_57_ = v_isSharedCheck_63_;
goto v_resetjp_55_;
}
v_resetjp_55_:
{
lean_object* v___x_59_; 
if (v_isShared_57_ == 0)
{
lean_ctor_set(v___x_56_, 0, v_fst_48_);
v___x_59_ = v___x_56_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_fst_48_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_cache_51_);
lean_ctor_set(v_reuseFailAlloc_62_, 2, v_zetaDeltaFVarIds_52_);
lean_ctor_set(v_reuseFailAlloc_62_, 3, v_postponed_53_);
lean_ctor_set(v_reuseFailAlloc_62_, 4, v_diag_54_);
v___x_59_ = v_reuseFailAlloc_62_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_60_; uint8_t v_tag_61_; 
v___x_60_ = lean_st_ref_put(v___y_43_, v___x_59_);
v_tag_61_ = 0;
struct lean_results_1 _res = {v_snd_49_, v_tag_61_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg___boxed(lean_object* v_l_65_, lean_object* v___y_66_, lean_object* v___y_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg(v_l_65_, v___y_66_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec(v___y_66_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0(lean_object* v_l_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
return l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg(v_l_69_, v___y_76_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___boxed(lean_object* v_l_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0(v_l_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(lean_object* v_e_94_, lean_object* v___y_95_){
_start:
{
uint8_t v___x_97_; 
v___x_97_ = l_Lean_Expr_hasMVar(v_e_94_);
if (v___x_97_ == 0)
{
uint8_t v_tag_98_; 
v_tag_98_ = 0;
struct lean_results_1 _res = {v_e_94_, v_tag_98_};
return _res;
}
else
{
lean_object* v___x_99_; lean_object* v_mctx_100_; lean_object* v___x_101_; lean_object* v_fst_102_; lean_object* v_snd_103_; lean_object* v___x_104_; lean_object* v_cache_105_; lean_object* v_zetaDeltaFVarIds_106_; lean_object* v_postponed_107_; lean_object* v_diag_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_117_; 
v___x_99_ = lean_st_ref_get(v___y_95_);
v_mctx_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc_ref(v_mctx_100_);
lean_dec(v___x_99_);
v___x_101_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_94_, v_mctx_100_);
v_fst_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_fst_102_);
v_snd_103_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_snd_103_);
lean_dec_ref(v___x_101_);
v___x_104_ = lean_st_ref_take(v___y_95_);
v_cache_105_ = lean_ctor_get(v___x_104_, 1);
v_zetaDeltaFVarIds_106_ = lean_ctor_get(v___x_104_, 2);
v_postponed_107_ = lean_ctor_get(v___x_104_, 3);
v_diag_108_ = lean_ctor_get(v___x_104_, 4);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_104_);
if (v_isSharedCheck_117_ == 0)
{
lean_object* v_unused_118_; 
v_unused_118_ = lean_ctor_get(v___x_104_, 0);
lean_dec(v_unused_118_);
v___x_110_ = v___x_104_;
v_isShared_111_ = v_isSharedCheck_117_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_diag_108_);
lean_inc(v_postponed_107_);
lean_inc(v_zetaDeltaFVarIds_106_);
lean_inc(v_cache_105_);
lean_dec(v___x_104_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_117_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_113_; 
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 0, v_snd_103_);
v___x_113_ = v___x_110_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_snd_103_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_cache_105_);
lean_ctor_set(v_reuseFailAlloc_116_, 2, v_zetaDeltaFVarIds_106_);
lean_ctor_set(v_reuseFailAlloc_116_, 3, v_postponed_107_);
lean_ctor_set(v_reuseFailAlloc_116_, 4, v_diag_108_);
v___x_113_ = v_reuseFailAlloc_116_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
lean_object* v___x_114_; uint8_t v_tag_115_; 
v___x_114_ = lean_st_ref_put(v___y_95_, v___x_113_);
v_tag_115_ = 0;
struct lean_results_1 _res = {v_fst_102_, v_tag_115_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg___boxed(lean_object* v_e_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(v_e_119_, v___y_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v___y_120_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4(lean_object* v_e_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(v_e_123_, v___y_130_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___boxed(lean_object* v_e_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4(v_e_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
return v_res_147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0(lean_object* v_k_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v___x_159_; 
lean_inc(v___y_153_);
lean_inc_ref(v___y_152_);
lean_inc(v___y_151_);
lean_inc_ref(v___y_150_);
lean_inc(v___y_149_);
v___x_159_ = lean_apply_10(v_k_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_159_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_159_);
lean_dec_ref(v___x_159_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0___boxed(lean_object* v_k_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0(v_k_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg(lean_object* v_k_172_, uint8_t v_allowLevelAssignments_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v___f_184_; lean_object* v___y_185_; uint8_t v___y_186_; 
lean_inc(v___y_178_);
lean_inc_ref(v___y_177_);
lean_inc(v___y_176_);
lean_inc_ref(v___y_175_);
lean_inc(v___y_174_);
v___f_184_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_184_, 0, v_k_172_);
lean_closure_set(v___f_184_, 1, v___y_174_);
lean_closure_set(v___f_184_, 2, v___y_175_);
lean_closure_set(v___f_184_, 3, v___y_176_);
lean_closure_set(v___f_184_, 4, v___y_177_);
lean_closure_set(v___f_184_, 5, v___y_178_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_173_, v___f_184_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
v___y_185_ = _res.v0;
v___y_186_ = _res.v1;
}
if (v___y_186_ == 0)
{
struct lean_results_1 _res = {v___y_185_, v___y_186_};
return _res;
}
else
{
uint8_t v_tag_187_; 
v_tag_187_ = 1;
struct lean_results_1 _res = {v___y_185_, v_tag_187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg___boxed(lean_object* v_k_188_, lean_object* v_allowLevelAssignments_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_200_; lean_object* v_res_201_; 
v_allowLevelAssignments_boxed_200_ = lean_unbox(v_allowLevelAssignments_189_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg(v_k_188_, v_allowLevelAssignments_boxed_200_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec(v___y_190_);
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6(lean_object* v_00_u03b1_202_, lean_object* v_k_203_, uint8_t v_allowLevelAssignments_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg(v_k_203_, v_allowLevelAssignments_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___boxed(lean_object* v_00_u03b1_217_, lean_object* v_k_218_, lean_object* v_allowLevelAssignments_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_230_; lean_object* v_res_231_; 
v_allowLevelAssignments_boxed_230_ = lean_unbox(v_allowLevelAssignments_219_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6(v_00_u03b1_217_, v_k_218_, v_allowLevelAssignments_boxed_230_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
return v_res_231_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg(lean_object* v_keys_232_, lean_object* v_k_233_, uint8_t v_miss_234_, size_t v_i_235_){
_start:
{
size_t v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_array_size(v_keys_232_);
v___x_237_ = lean_usize_dec_lt(v_i_235_, v___x_236_);
if (v___x_237_ == 0)
{
return v_miss_234_;
}
else
{
lean_object* v_key_238_; uint8_t v___x_239_; 
v_key_238_ = lean_array_uget_borrowed(v_keys_232_, v_i_235_);
v___x_239_ = l_Lean_instBEqMVarId_beq(v_k_233_, v_key_238_);
if (v___x_239_ == 0)
{
size_t v___x_240_; size_t v___x_241_; 
v___x_240_ = ((size_t)1ULL);
v___x_241_ = lean_usize_add(v_i_235_, v___x_240_);
v_i_235_ = v___x_241_;
goto _start;
}
else
{
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_keys_243_, lean_object* v_k_244_, lean_object* v_miss_245_, lean_object* v_i_246_){
_start:
{
uint8_t v_miss_boxed_247_; size_t v_i_boxed_248_; uint8_t v_res_249_; lean_object* v_r_250_; 
v_miss_boxed_247_ = lean_unbox(v_miss_245_);
v_i_boxed_248_ = lean_unbox_usize(v_i_246_);
lean_dec(v_i_246_);
v_res_249_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg(v_keys_243_, v_k_244_, v_miss_boxed_247_, v_i_boxed_248_);
lean_dec(v_k_244_);
lean_dec_ref(v_keys_243_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg(lean_object* v_x_251_, size_t v_x_252_, lean_object* v_x_253_){
_start:
{
if (lean_ptr_tag(v_x_251_) == 0)
{
lean_object* v_es_254_; lean_object* v___x_255_; size_t v___x_256_; size_t v___x_257_; lean_object* v_j_258_; lean_object* v___x_259_; 
v_es_254_ = lean_ctor_get(v_x_251_, 0);
v___x_255_ = lean_box(2);
v___x_256_ = ((size_t)31ULL);
v___x_257_ = lean_usize_land(v_x_252_, v___x_256_);
v_j_258_ = lean_usize_to_nat(v___x_257_);
v___x_259_ = lean_array_get_borrowed(v___x_255_, v_es_254_, v_j_258_);
lean_dec(v_j_258_);
switch(lean_obj_tag(v___x_259_))
{
case 0:
{
lean_object* v_key_260_; uint8_t v___x_261_; 
v_key_260_ = lean_ctor_get(v___x_259_, 0);
v___x_261_ = l_Lean_instBEqMVarId_beq(v_x_253_, v_key_260_);
return v___x_261_;
}
case 1:
{
lean_object* v_node_262_; size_t v___x_263_; size_t v___x_264_; 
v_node_262_ = lean_ctor_get(v___x_259_, 0);
v___x_263_ = ((size_t)5ULL);
v___x_264_ = lean_usize_shift_right(v_x_252_, v___x_263_);
v_x_251_ = v_node_262_;
v_x_252_ = v___x_264_;
goto _start;
}
case 2:
{
uint8_t v___x_266_; 
v___x_266_ = 0;
return v___x_266_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_267_; uint8_t v___x_268_; size_t v_i_269_; uint8_t v___x_270_; 
v_ks_267_ = lean_ctor_get(v_x_251_, 0);
v___x_268_ = 0;
v_i_269_ = ((size_t)0ULL);
v___x_270_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg(v_ks_267_, v_x_253_, v___x_268_, v_i_269_);
return v___x_270_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_x_271_, lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
size_t v_x_39041__boxed_274_; uint8_t v_res_275_; lean_object* v_r_276_; 
v_x_39041__boxed_274_ = lean_unbox_usize(v_x_272_);
lean_dec(v_x_272_);
v_res_275_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg(v_x_271_, v_x_39041__boxed_274_, v_x_273_);
lean_dec(v_x_273_);
lean_dec_ref(v_x_271_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg(lean_object* v_x_277_, lean_object* v_x_278_){
_start:
{
uint64_t v___x_279_; size_t v___x_280_; uint8_t v___x_281_; 
v___x_279_ = l_Lean_instHashableMVarId_hash(v_x_278_);
v___x_280_ = lean_uint64_to_usize(v___x_279_);
v___x_281_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg(v_x_277_, v___x_280_, v_x_278_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg___boxed(lean_object* v_x_282_, lean_object* v_x_283_){
_start:
{
uint8_t v_res_284_; lean_object* v_r_285_; 
v_res_284_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg(v_x_282_, v_x_283_);
lean_dec(v_x_283_);
lean_dec_ref(v_x_282_);
v_r_285_ = lean_box(v_res_284_);
return v_r_285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg(lean_object* v_mvarId_286_, lean_object* v___y_287_){
_start:
{
lean_object* v___x_289_; lean_object* v_mctx_290_; lean_object* v_eAssignment_291_; uint8_t v___x_292_; uint8_t v_tag_293_; lean_object* v___x_294_; 
v___x_289_ = lean_st_ref_get(v___y_287_);
v_mctx_290_ = lean_ctor_get(v___x_289_, 0);
lean_inc_ref(v_mctx_290_);
lean_dec(v___x_289_);
v_eAssignment_291_ = lean_ctor_get(v_mctx_290_, 8);
lean_inc_ref(v_eAssignment_291_);
lean_dec_ref(v_mctx_290_);
v___x_292_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg(v_eAssignment_291_, v_mvarId_286_);
lean_dec_ref(v_eAssignment_291_);
v_tag_293_ = 0;
v___x_294_ = lean_box(v___x_292_);
struct lean_results_1 _res = {v___x_294_, v_tag_293_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg___boxed(lean_object* v_mvarId_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
lean_object* v_res_298_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg(v_mvarId_295_, v___y_296_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec(v___y_296_);
lean_dec(v_mvarId_295_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12___redArg(lean_object* v_x_299_, lean_object* v_x_300_, lean_object* v_x_301_, lean_object* v_x_302_){
_start:
{
lean_object* v_ks_303_; lean_object* v_vs_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_328_; 
v_ks_303_ = lean_ctor_get(v_x_299_, 0);
v_vs_304_ = lean_ctor_get(v_x_299_, 1);
v_isSharedCheck_328_ = !lean_is_exclusive(v_x_299_);
if (v_isSharedCheck_328_ == 0)
{
v___x_306_ = v_x_299_;
v_isShared_307_ = v_isSharedCheck_328_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_vs_304_);
lean_inc(v_ks_303_);
lean_dec(v_x_299_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_328_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_308_ = lean_array_get_size(v_ks_303_);
v___x_309_ = lean_nat_dec_lt(v_x_300_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_313_; 
lean_dec(v_x_300_);
v___x_310_ = lean_array_push(v_ks_303_, v_x_301_);
v___x_311_ = lean_array_push(v_vs_304_, v_x_302_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v___x_311_);
lean_ctor_set(v___x_306_, 0, v___x_310_);
v___x_313_ = v___x_306_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
else
{
lean_object* v_k_x27_315_; uint8_t v___x_316_; 
v_k_x27_315_ = lean_array_fget_borrowed(v_ks_303_, v_x_300_);
v___x_316_ = l_Lean_instBEqMVarId_beq(v_x_301_, v_k_x27_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_318_; 
if (v_isShared_307_ == 0)
{
v___x_318_ = v___x_306_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_ks_303_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_vs_304_);
v___x_318_ = v_reuseFailAlloc_322_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = lean_unsigned_to_nat(1u);
v___x_320_ = lean_nat_add(v_x_300_, v___x_319_);
lean_dec(v_x_300_);
v_x_299_ = v___x_318_;
v_x_300_ = v___x_320_;
goto _start;
}
}
else
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_323_ = lean_array_fset(v_ks_303_, v_x_300_, v_x_301_);
v___x_324_ = lean_array_fset(v_vs_304_, v_x_300_, v_x_302_);
lean_dec(v_x_300_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v___x_324_);
lean_ctor_set(v___x_306_, 0, v___x_323_);
v___x_326_ = v___x_306_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v___x_324_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
return v___x_326_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11___redArg(lean_object* v_n_329_, lean_object* v_k_330_, lean_object* v_v_331_){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12___redArg(v_n_329_, v___x_332_, v_k_330_, v_v_331_);
return v___x_333_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(lean_object* v_x_335_, size_t v_x_336_, size_t v_x_337_, lean_object* v_x_338_, lean_object* v_x_339_){
_start:
{
if (lean_ptr_tag(v_x_335_) == 0)
{
lean_object* v_es_340_; size_t v___x_341_; size_t v___x_342_; lean_object* v_j_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
v_es_340_ = lean_ctor_get(v_x_335_, 0);
v___x_341_ = ((size_t)31ULL);
v___x_342_ = lean_usize_land(v_x_336_, v___x_341_);
v_j_343_ = lean_usize_to_nat(v___x_342_);
v___x_344_ = lean_array_get_size(v_es_340_);
v___x_345_ = lean_nat_dec_lt(v_j_343_, v___x_344_);
if (v___x_345_ == 0)
{
lean_dec(v_j_343_);
lean_dec(v_x_339_);
lean_dec(v_x_338_);
return v_x_335_;
}
else
{
lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_385_; 
lean_inc_ref(v_es_340_);
v_isSharedCheck_385_ = !lean_is_exclusive(v_x_335_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; 
v_unused_386_ = lean_ctor_get(v_x_335_, 0);
lean_dec(v_unused_386_);
v___x_347_ = v_x_335_;
v_isShared_348_ = v_isSharedCheck_385_;
goto v_resetjp_346_;
}
else
{
lean_dec(v_x_335_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_385_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v_xs_349_; lean_object* v_v_350_; lean_object* v___x_351_; lean_object* v_xs_x27_352_; lean_object* v___y_354_; 
v_xs_349_ = lean_ensure_exclusive_array(v_es_340_);
v_v_350_ = lean_array_fget_borrowed(v_xs_349_, v_j_343_);
v___x_351_ = lean_box(0);
v_xs_x27_352_ = lean_array_fset_exclusive_no_dec(v_xs_349_, v_j_343_, v___x_351_);
switch(lean_obj_tag(v_v_350_))
{
case 0:
{
lean_object* v_key_359_; lean_object* v_val_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_370_; 
v_key_359_ = lean_ctor_get(v_v_350_, 0);
v_val_360_ = lean_ctor_get(v_v_350_, 1);
v_isSharedCheck_370_ = !lean_is_exclusive(v_v_350_);
if (v_isSharedCheck_370_ == 0)
{
v___x_362_ = v_v_350_;
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_val_360_);
lean_inc(v_key_359_);
lean_dec(v_v_350_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
uint8_t v___x_364_; 
v___x_364_ = l_Lean_instBEqMVarId_beq(v_x_338_, v_key_359_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; lean_object* v___x_366_; 
lean_del_object(v___x_362_);
v___x_365_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_359_, v_val_360_, v_x_338_, v_x_339_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
v___y_354_ = v___x_366_;
goto v___jp_353_;
}
else
{
lean_object* v___x_368_; 
lean_dec(v_val_360_);
lean_dec(v_key_359_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v_x_339_);
lean_ctor_set(v___x_362_, 0, v_x_338_);
v___x_368_ = v___x_362_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_x_338_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_x_339_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
v___y_354_ = v___x_368_;
goto v___jp_353_;
}
}
}
}
case 1:
{
lean_object* v_node_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_383_; 
v_node_371_ = lean_ctor_get(v_v_350_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v_v_350_);
if (v_isSharedCheck_383_ == 0)
{
v___x_373_ = v_v_350_;
v_isShared_374_ = v_isSharedCheck_383_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_node_371_);
lean_dec(v_v_350_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_383_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
size_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_375_ = ((size_t)5ULL);
v___x_376_ = lean_usize_shift_right(v_x_336_, v___x_375_);
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_add(v_x_337_, v___x_377_);
v___x_379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(v_node_371_, v___x_376_, v___x_378_, v_x_338_, v_x_339_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_379_);
v___x_381_ = v___x_373_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
v___y_354_ = v___x_381_;
goto v___jp_353_;
}
}
}
case 2:
{
lean_object* v___x_384_; 
v___x_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_384_, 0, v_x_338_);
lean_ctor_set(v___x_384_, 1, v_x_339_);
v___y_354_ = v___x_384_;
goto v___jp_353_;
}
default: LEAN_UNREACHABLE();
}
v___jp_353_:
{
lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_355_ = lean_array_fset(v_xs_x27_352_, v_j_343_, v___y_354_);
lean_dec(v_j_343_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_355_);
v___x_357_ = v___x_347_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
}
else
{
lean_object* v_ks_387_; lean_object* v_vs_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_406_; 
v_ks_387_ = lean_ctor_get(v_x_335_, 0);
v_vs_388_ = lean_ctor_get(v_x_335_, 1);
v_isSharedCheck_406_ = !lean_is_exclusive(v_x_335_);
if (v_isSharedCheck_406_ == 0)
{
v___x_390_ = v_x_335_;
v_isShared_391_ = v_isSharedCheck_406_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_vs_388_);
lean_inc(v_ks_387_);
lean_dec(v_x_335_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_406_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_391_ == 0)
{
v___x_393_ = v___x_390_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v_ks_387_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_vs_388_);
v___x_393_ = v_reuseFailAlloc_405_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v_newNode_394_; size_t v___x_395_; uint8_t v___x_396_; 
v_newNode_394_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11___redArg(v___x_393_, v_x_338_, v_x_339_);
v___x_395_ = ((size_t)7ULL);
v___x_396_ = lean_usize_dec_le(v___x_395_, v_x_337_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_397_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_394_);
v___x_398_ = lean_unsigned_to_nat(4u);
v___x_399_ = lean_nat_dec_lt(v___x_397_, v___x_398_);
lean_dec(v___x_397_);
if (v___x_399_ == 0)
{
lean_object* v_ks_400_; lean_object* v_vs_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_ks_400_ = lean_ctor_get(v_newNode_394_, 0);
lean_inc_ref(v_ks_400_);
v_vs_401_ = lean_ctor_get(v_newNode_394_, 1);
lean_inc_ref(v_vs_401_);
lean_dec_ref(v_newNode_394_);
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___closed__0);
v___x_404_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg(v_x_337_, v_ks_400_, v_vs_401_, v___x_402_, v___x_403_);
lean_dec_ref(v_vs_401_);
lean_dec_ref(v_ks_400_);
return v___x_404_;
}
else
{
return v_newNode_394_;
}
}
else
{
return v_newNode_394_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg(size_t v_depth_407_, lean_object* v_keys_408_, lean_object* v_vals_409_, lean_object* v_i_410_, lean_object* v_entries_411_){
_start:
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = lean_array_get_size(v_keys_408_);
v___x_413_ = lean_nat_dec_lt(v_i_410_, v___x_412_);
if (v___x_413_ == 0)
{
lean_dec(v_i_410_);
return v_entries_411_;
}
else
{
lean_object* v_k_414_; lean_object* v_v_415_; uint64_t v___x_416_; size_t v_h_417_; size_t v___x_418_; lean_object* v___x_419_; size_t v___x_420_; size_t v___x_421_; size_t v___x_422_; size_t v_h_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v_k_414_ = lean_array_fget_borrowed(v_keys_408_, v_i_410_);
v_v_415_ = lean_array_fget_borrowed(v_vals_409_, v_i_410_);
v___x_416_ = l_Lean_instHashableMVarId_hash(v_k_414_);
v_h_417_ = lean_uint64_to_usize(v___x_416_);
v___x_418_ = ((size_t)5ULL);
v___x_419_ = lean_unsigned_to_nat(1u);
v___x_420_ = ((size_t)1ULL);
v___x_421_ = lean_usize_sub(v_depth_407_, v___x_420_);
v___x_422_ = lean_usize_mul(v___x_418_, v___x_421_);
v_h_423_ = lean_usize_shift_right(v_h_417_, v___x_422_);
v___x_424_ = lean_nat_add(v_i_410_, v___x_419_);
lean_dec(v_i_410_);
lean_inc(v_v_415_);
lean_inc(v_k_414_);
v___x_425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(v_entries_411_, v_h_423_, v_depth_407_, v_k_414_, v_v_415_);
v_i_410_ = v___x_424_;
v_entries_411_ = v___x_425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg___boxed(lean_object* v_depth_427_, lean_object* v_keys_428_, lean_object* v_vals_429_, lean_object* v_i_430_, lean_object* v_entries_431_){
_start:
{
size_t v_depth_boxed_432_; lean_object* v_res_433_; 
v_depth_boxed_432_ = lean_unbox_usize(v_depth_427_);
lean_dec(v_depth_427_);
v_res_433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg(v_depth_boxed_432_, v_keys_428_, v_vals_429_, v_i_430_, v_entries_431_);
lean_dec_ref(v_vals_429_);
lean_dec_ref(v_keys_428_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg___boxed(lean_object* v_x_434_, lean_object* v_x_435_, lean_object* v_x_436_, lean_object* v_x_437_, lean_object* v_x_438_){
_start:
{
size_t v_x_39185__boxed_439_; size_t v_x_39186__boxed_440_; lean_object* v_res_441_; 
v_x_39185__boxed_439_ = lean_unbox_usize(v_x_435_);
lean_dec(v_x_435_);
v_x_39186__boxed_440_ = lean_unbox_usize(v_x_436_);
lean_dec(v_x_436_);
v_res_441_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(v_x_434_, v_x_39185__boxed_439_, v_x_39186__boxed_440_, v_x_437_, v_x_438_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4___redArg(lean_object* v_x_442_, lean_object* v_x_443_, lean_object* v_x_444_){
_start:
{
uint64_t v___x_445_; size_t v___x_446_; size_t v___x_447_; lean_object* v___x_448_; 
v___x_445_ = l_Lean_instHashableMVarId_hash(v_x_443_);
v___x_446_ = lean_uint64_to_usize(v___x_445_);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(v_x_442_, v___x_446_, v___x_447_, v_x_443_, v_x_444_);
return v___x_448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg(lean_object* v_mvarId_449_, lean_object* v_val_450_, lean_object* v___y_451_){
_start:
{
lean_object* v___x_453_; lean_object* v_mctx_454_; lean_object* v_cache_455_; lean_object* v_zetaDeltaFVarIds_456_; lean_object* v_postponed_457_; lean_object* v_diag_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_487_; 
v___x_453_ = lean_st_ref_take(v___y_451_);
v_mctx_454_ = lean_ctor_get(v___x_453_, 0);
v_cache_455_ = lean_ctor_get(v___x_453_, 1);
v_zetaDeltaFVarIds_456_ = lean_ctor_get(v___x_453_, 2);
v_postponed_457_ = lean_ctor_get(v___x_453_, 3);
v_diag_458_ = lean_ctor_get(v___x_453_, 4);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_453_);
if (v_isSharedCheck_487_ == 0)
{
v___x_460_ = v___x_453_;
v_isShared_461_ = v_isSharedCheck_487_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_diag_458_);
lean_inc(v_postponed_457_);
lean_inc(v_zetaDeltaFVarIds_456_);
lean_inc(v_cache_455_);
lean_inc(v_mctx_454_);
lean_dec(v___x_453_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_487_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v_depth_462_; lean_object* v_levelAssignDepth_463_; lean_object* v_lmvarCounter_464_; lean_object* v_mvarCounter_465_; lean_object* v_lDecls_466_; lean_object* v_decls_467_; lean_object* v_userNames_468_; lean_object* v_lAssignment_469_; lean_object* v_eAssignment_470_; lean_object* v_dAssignment_471_; lean_object* v_instanceTypedMVars_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_486_; 
v_depth_462_ = lean_ctor_get(v_mctx_454_, 0);
v_levelAssignDepth_463_ = lean_ctor_get(v_mctx_454_, 1);
v_lmvarCounter_464_ = lean_ctor_get(v_mctx_454_, 2);
v_mvarCounter_465_ = lean_ctor_get(v_mctx_454_, 3);
v_lDecls_466_ = lean_ctor_get(v_mctx_454_, 4);
v_decls_467_ = lean_ctor_get(v_mctx_454_, 5);
v_userNames_468_ = lean_ctor_get(v_mctx_454_, 6);
v_lAssignment_469_ = lean_ctor_get(v_mctx_454_, 7);
v_eAssignment_470_ = lean_ctor_get(v_mctx_454_, 8);
v_dAssignment_471_ = lean_ctor_get(v_mctx_454_, 9);
v_instanceTypedMVars_472_ = lean_ctor_get(v_mctx_454_, 10);
v_isSharedCheck_486_ = !lean_is_exclusive(v_mctx_454_);
if (v_isSharedCheck_486_ == 0)
{
v___x_474_ = v_mctx_454_;
v_isShared_475_ = v_isSharedCheck_486_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_instanceTypedMVars_472_);
lean_inc(v_dAssignment_471_);
lean_inc(v_eAssignment_470_);
lean_inc(v_lAssignment_469_);
lean_inc(v_userNames_468_);
lean_inc(v_decls_467_);
lean_inc(v_lDecls_466_);
lean_inc(v_mvarCounter_465_);
lean_inc(v_lmvarCounter_464_);
lean_inc(v_levelAssignDepth_463_);
lean_inc(v_depth_462_);
lean_dec(v_mctx_454_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_486_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_479_; 
v___x_476_ = lean_box(0);
v___x_477_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4___redArg(v_eAssignment_470_, v_mvarId_449_, v_val_450_);
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 8, v___x_477_);
v___x_479_ = v___x_474_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_depth_462_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_levelAssignDepth_463_);
lean_ctor_set(v_reuseFailAlloc_485_, 2, v_lmvarCounter_464_);
lean_ctor_set(v_reuseFailAlloc_485_, 3, v_mvarCounter_465_);
lean_ctor_set(v_reuseFailAlloc_485_, 4, v_lDecls_466_);
lean_ctor_set(v_reuseFailAlloc_485_, 5, v_decls_467_);
lean_ctor_set(v_reuseFailAlloc_485_, 6, v_userNames_468_);
lean_ctor_set(v_reuseFailAlloc_485_, 7, v_lAssignment_469_);
lean_ctor_set(v_reuseFailAlloc_485_, 8, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_485_, 9, v_dAssignment_471_);
lean_ctor_set(v_reuseFailAlloc_485_, 10, v_instanceTypedMVars_472_);
v___x_479_ = v_reuseFailAlloc_485_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
lean_object* v___x_481_; 
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 0, v___x_479_);
v___x_481_ = v___x_460_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_cache_455_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v_zetaDeltaFVarIds_456_);
lean_ctor_set(v_reuseFailAlloc_484_, 3, v_postponed_457_);
lean_ctor_set(v_reuseFailAlloc_484_, 4, v_diag_458_);
v___x_481_ = v_reuseFailAlloc_484_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
v___x_482_ = lean_st_ref_put(v___y_451_, v___x_481_);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_483_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg___boxed(lean_object* v_mvarId_488_, lean_object* v_val_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg(v_mvarId_488_, v_val_489_, v___y_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_490_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0(lean_object* v_mvarId_493_, lean_object* v_fst_494_, lean_object* v_a_495_, uint8_t v___y_496_, lean_object* v___x_497_, lean_object* v_val_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v___y_509_; uint8_t v___y_510_; 
lean_inc_ref(v_val_498_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg(v_mvarId_493_, v_val_498_, v___y_505_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
if (v___y_510_ == 0)
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v_tag_516_; 
lean_dec(v___y_509_);
v___x_511_ = lean_array_fset(v_fst_494_, v_a_495_, v_val_498_);
v___x_512_ = lean_box(v___y_496_);
v___x_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_511_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_497_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
v_tag_516_ = 0;
struct lean_results_1 _res = {v___x_515_, v_tag_516_};
return _res;
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_val_498_);
lean_dec(v___x_497_);
lean_dec(v_fst_494_);
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_509_, v_tag_517_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0___boxed(lean_object* v_mvarId_518_, lean_object* v_fst_519_, lean_object* v_a_520_, lean_object* v___y_521_, lean_object* v___x_522_, lean_object* v_val_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_){
_start:
{
uint8_t v___y_39402__boxed_534_; lean_object* v_res_535_; 
v___y_39402__boxed_534_ = lean_unbox(v___y_521_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0(v_mvarId_518_, v_fst_519_, v_a_520_, v___y_39402__boxed_534_, v___x_522_, v_val_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_);
v_res_535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_535_, 0, _res.v0);
}
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec(v_a_520_);
return v_res_535_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg(lean_object* v_upperBound_536_, lean_object* v_mvarCounterSaved_537_, lean_object* v_d_538_, lean_object* v_thm_539_, lean_object* v_a_540_, lean_object* v_b_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
lean_object* v_a_553_; lean_object* v___y_559_; uint8_t v___x_566_; 
v___x_566_ = lean_nat_dec_lt(v_a_540_, v_upperBound_536_);
if (v___x_566_ == 0)
{
uint8_t v_tag_567_; 
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_567_ = 0;
struct lean_results_1 _res = {v_b_541_, v_tag_567_};
return _res;
}
else
{
lean_object* v_snd_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_666_; 
v_snd_568_ = lean_ctor_get(v_b_541_, 1);
v_isSharedCheck_666_ = !lean_is_exclusive(v_b_541_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; 
v_unused_667_ = lean_ctor_get(v_b_541_, 0);
lean_dec(v_unused_667_);
v___x_570_ = v_b_541_;
v_isShared_571_ = v_isSharedCheck_666_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_snd_568_);
lean_dec(v_b_541_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_666_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_665_; 
v_fst_572_ = lean_ctor_get(v_snd_568_, 0);
v_snd_573_ = lean_ctor_get(v_snd_568_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_snd_568_);
if (v_isSharedCheck_665_ == 0)
{
v___x_575_ = v_snd_568_;
v_isShared_576_ = v_isSharedCheck_665_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_snd_573_);
lean_inc(v_fst_572_);
lean_dec(v_snd_568_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_665_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_box(0);
v___x_578_ = lean_array_fget_borrowed(v_fst_572_, v_a_540_);
if (lean_obj_tag(v___x_578_) == 2)
{
lean_object* v_mvarId_579_; lean_object* v___y_580_; uint8_t v___y_581_; 
v_mvarId_579_ = lean_ctor_get(v___x_578_, 0);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg(v_mvarId_579_, v___y_548_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
if (v___y_581_ == 0)
{
uint8_t v___x_582_; 
v___x_582_ = lean_unbox(v___y_580_);
lean_dec(v___y_580_);
if (v___x_582_ == 0)
{
lean_object* v___y_583_; uint8_t v___y_584_; 
lean_inc(v_mvarId_579_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_579_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v_type_585_; lean_object* v_index_586_; uint8_t v___x_587_; 
v_type_585_ = lean_ctor_get(v___y_583_, 2);
lean_inc_ref(v_type_585_);
v_index_586_ = lean_ctor_get(v___y_583_, 6);
lean_inc(v_index_586_);
lean_dec(v___y_583_);
v___x_587_ = lean_nat_dec_le(v_mvarCounterSaved_537_, v_index_586_);
lean_dec(v_index_586_);
if (v___x_587_ == 0)
{
lean_object* v___x_589_; 
lean_dec_ref(v_type_585_);
if (v_isShared_576_ == 0)
{
v___x_589_ = v___x_575_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_fst_572_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_snd_573_);
v___x_589_ = v_reuseFailAlloc_593_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_591_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 1, v___x_589_);
lean_ctor_set(v___x_570_, 0, v___x_577_);
v___x_591_ = v___x_570_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v___x_589_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
v_a_553_ = v___x_591_;
goto v___jp_552_;
}
}
}
else
{
lean_object* v___x_594_; 
lean_inc_ref(v_d_538_);
lean_inc(v___y_550_);
lean_inc_ref(v___y_549_);
lean_inc(v___y_548_);
lean_inc_ref(v___y_547_);
lean_inc(v___y_546_);
lean_inc_ref(v___y_545_);
lean_inc(v___y_544_);
lean_inc_ref(v___y_543_);
lean_inc(v___y_542_);
v___x_594_ = lean_apply_11(v_d_538_, v_type_585_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, lean_box(0));
if (lean_ptr_tag(v___x_594_) == 0)
{
lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_633_; 
v_a_595_ = lean_ctor_get(v___x_594_, 0);
v_isSharedCheck_633_ = !lean_is_exclusive(v___x_594_);
if (v_isSharedCheck_633_ == 0)
{
v___x_597_ = v___x_594_;
v_isShared_598_ = v_isSharedCheck_633_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_dec(v___x_594_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_633_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
uint8_t v___y_600_; 
if (lean_obj_tag(v_a_595_) == 0)
{
uint8_t v___x_613_; 
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v___x_613_ = lean_unbox(v_snd_573_);
lean_dec(v_snd_573_);
if (v___x_613_ == 0)
{
uint8_t v_contextDependent_614_; 
v_contextDependent_614_ = lean_ctor_get_uint8(v_a_595_, 0);
lean_dec_ref_known(v_a_595_, 0);
v___y_600_ = v_contextDependent_614_;
goto v___jp_599_;
}
else
{
lean_dec_ref_known(v_a_595_, 0);
v___y_600_ = v___x_566_;
goto v___jp_599_;
}
}
else
{
lean_object* v_proof_615_; uint8_t v_contextDependent_616_; uint8_t v___y_618_; uint8_t v___x_632_; 
lean_inc(v_mvarId_579_);
lean_del_object(v___x_597_);
lean_del_object(v___x_575_);
lean_del_object(v___x_570_);
v_proof_615_ = lean_ctor_get(v_a_595_, 0);
lean_inc_ref(v_proof_615_);
v_contextDependent_616_ = lean_ctor_get_uint8(v_a_595_, sizeof(void*)*1);
lean_dec_ref_known(v_a_595_, 1);
v___x_632_ = lean_unbox(v_snd_573_);
lean_dec(v_snd_573_);
if (v___x_632_ == 0)
{
v___y_618_ = v_contextDependent_616_;
goto v___jp_617_;
}
else
{
v___y_618_ = v___x_566_;
goto v___jp_617_;
}
v___jp_617_:
{
lean_object* v_rhsVarMask_619_; uint8_t v___x_620_; 
v_rhsVarMask_619_ = lean_ctor_get(v_thm_539_, 3);
v___x_620_ = l_Nat_testBit(v_rhsVarMask_619_, v_a_540_);
if (v___x_620_ == 0)
{
lean_object* v___y_621_; uint8_t v___y_622_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(v_proof_615_, v___y_548_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
lean_object* v___x_623_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0(v_mvarId_579_, v_fst_572_, v_a_540_, v___y_618_, v___x_577_, v___y_621_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___x_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_623_, 0, _res.v0);
}
v___y_559_ = v___x_623_;
goto v___jp_558_;
}
else
{
uint8_t v_tag_624_; 
lean_dec(v_mvarId_579_);
lean_dec(v_fst_572_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_624_};
return _res;
}
}
else
{
lean_object* v___y_625_; uint8_t v___y_626_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__4___redArg(v_proof_615_, v___y_548_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_627_; uint8_t v___y_628_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_625_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
lean_object* v___x_629_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___lam__0(v_mvarId_579_, v_fst_572_, v_a_540_, v___y_618_, v___x_577_, v___y_627_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___x_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_629_, 0, _res.v0);
}
v___y_559_ = v___x_629_;
goto v___jp_558_;
}
else
{
uint8_t v_tag_630_; 
lean_dec(v_mvarId_579_);
lean_dec(v_fst_572_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_630_};
return _res;
}
}
else
{
uint8_t v_tag_631_; 
lean_dec(v_mvarId_579_);
lean_dec(v_fst_572_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_631_};
return _res;
}
}
}
}
v___jp_599_:
{
lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_601_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_600_);
if (v_isShared_598_ == 0)
{
lean_ctor_set_tag(v___x_597_, 1);
lean_ctor_set(v___x_597_, 0, v___x_601_);
v___x_603_ = v___x_597_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_601_);
v___x_603_ = v_reuseFailAlloc_612_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; lean_object* v___x_606_; 
v___x_604_ = lean_box(v___y_600_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_604_);
v___x_606_ = v___x_575_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_fst_572_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v___x_604_);
v___x_606_ = v_reuseFailAlloc_611_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_object* v___x_608_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 1, v___x_606_);
lean_ctor_set(v___x_570_, 0, v___x_603_);
v___x_608_ = v___x_570_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v___x_606_);
v___x_608_ = v_reuseFailAlloc_610_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
uint8_t v_tag_609_; 
v_tag_609_ = 0;
struct lean_results_1 _res = {v___x_608_, v_tag_609_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_634_; uint8_t v_tag_635_; 
lean_del_object(v___x_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_del_object(v___x_570_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_a_634_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_a_634_);
lean_dec_ref_known(v___x_594_, 1);
v_tag_635_ = 1;
struct lean_results_1 _res = {v_a_634_, v_tag_635_};
return _res;
}
}
}
else
{
uint8_t v_tag_636_; 
lean_del_object(v___x_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_del_object(v___x_570_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_636_};
return _res;
}
}
else
{
lean_object* v___y_637_; uint8_t v___y_638_; 
lean_inc_ref(v___x_578_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_578_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
lean_object* v___x_639_; lean_object* v___x_641_; 
v___x_639_ = lean_array_fset(v_fst_572_, v_a_540_, v___y_637_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_639_);
v___x_641_ = v___x_575_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_snd_573_);
v___x_641_ = v_reuseFailAlloc_645_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_643_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 1, v___x_641_);
lean_ctor_set(v___x_570_, 0, v___x_577_);
v___x_643_ = v___x_570_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v___x_641_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
v_a_553_ = v___x_643_;
goto v___jp_552_;
}
}
}
else
{
uint8_t v_tag_646_; 
lean_del_object(v___x_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_del_object(v___x_570_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_646_};
return _res;
}
}
}
else
{
uint8_t v_tag_647_; 
lean_del_object(v___x_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_del_object(v___x_570_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_647_};
return _res;
}
}
else
{
uint8_t v___x_648_; 
v___x_648_ = l_Lean_Expr_hasMVar(v___x_578_);
if (v___x_648_ == 0)
{
lean_object* v___x_650_; 
if (v_isShared_576_ == 0)
{
v___x_650_ = v___x_575_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_fst_572_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_snd_573_);
v___x_650_ = v_reuseFailAlloc_654_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_652_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 1, v___x_650_);
lean_ctor_set(v___x_570_, 0, v___x_577_);
v___x_652_ = v___x_570_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
v_a_553_ = v___x_652_;
goto v___jp_552_;
}
}
}
else
{
lean_object* v___y_655_; uint8_t v___y_656_; 
lean_inc(v___x_578_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___x_578_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_655_ = _res.v0;
v___y_656_ = _res.v1;
}
if (v___y_656_ == 0)
{
lean_object* v___x_657_; lean_object* v___x_659_; 
v___x_657_ = lean_array_fset(v_fst_572_, v_a_540_, v___y_655_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_657_);
v___x_659_ = v___x_575_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_snd_573_);
v___x_659_ = v_reuseFailAlloc_663_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_661_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 1, v___x_659_);
lean_ctor_set(v___x_570_, 0, v___x_577_);
v___x_661_ = v___x_570_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
v_a_553_ = v___x_661_;
goto v___jp_552_;
}
}
}
else
{
uint8_t v_tag_664_; 
lean_del_object(v___x_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_del_object(v___x_570_);
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_tag_664_ = 1;
struct lean_results_1 _res = {v___y_655_, v_tag_664_};
return _res;
}
}
}
}
}
}
v___jp_552_:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = lean_unsigned_to_nat(1u);
v___x_555_ = lean_nat_add(v_a_540_, v___x_554_);
lean_dec(v_a_540_);
v_a_540_ = v___x_555_;
v_b_541_ = v_a_553_;
goto _start;
}
v___jp_558_:
{
if (lean_ptr_tag(v___y_559_) == 0)
{
lean_object* v_a_560_; 
v_a_560_ = lean_ctor_get(v___y_559_, 0);
lean_inc(v_a_560_);
lean_dec_ref_known(v___y_559_, 1);
if (lean_obj_tag(v_a_560_) == 0)
{
lean_object* v_a_561_; uint8_t v_tag_562_; 
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_a_561_ = lean_ctor_get(v_a_560_, 0);
lean_inc(v_a_561_);
lean_dec_ref_known(v_a_560_, 1);
v_tag_562_ = 0;
struct lean_results_1 _res = {v_a_561_, v_tag_562_};
return _res;
}
else
{
lean_object* v_a_563_; 
v_a_563_ = lean_ctor_get(v_a_560_, 0);
lean_inc(v_a_563_);
lean_dec_ref_known(v_a_560_, 1);
v_a_553_ = v_a_563_;
goto v___jp_552_;
}
}
else
{
lean_object* v_a_564_; uint8_t v_tag_565_; 
lean_dec(v_a_540_);
lean_dec_ref(v_d_538_);
v_a_564_ = lean_ctor_get(v___y_559_, 0);
lean_inc(v_a_564_);
lean_dec_ref_known(v___y_559_, 1);
v_tag_565_ = 1;
struct lean_results_1 _res = {v_a_564_, v_tag_565_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg___boxed(lean_object* v_upperBound_668_, lean_object* v_mvarCounterSaved_669_, lean_object* v_d_670_, lean_object* v_thm_671_, lean_object* v_a_672_, lean_object* v_b_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg(v_upperBound_668_, v_mvarCounterSaved_669_, v_d_670_, v_thm_671_, v_a_672_, v_b_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v___y_682_);
lean_dec_ref(v___y_681_);
lean_dec(v___y_680_);
lean_dec_ref(v___y_679_);
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v_thm_671_);
lean_dec(v_mvarCounterSaved_669_);
lean_dec(v_upperBound_668_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1(lean_object* v_x_685_, lean_object* v_x_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
if (!lean_is_scalar(v_x_685_))
{
lean_object* v_head_699_; lean_object* v_tail_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_711_; 
v_head_699_ = lean_ctor_get(v_x_685_, 0);
v_tail_700_ = lean_ctor_get(v_x_685_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v_x_685_);
if (v_isSharedCheck_711_ == 0)
{
v___x_702_ = v_x_685_;
v_isShared_703_ = v_isSharedCheck_711_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_tail_700_);
lean_inc(v_head_699_);
lean_dec(v_x_685_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_711_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___y_704_; uint8_t v___y_705_; lean_object* v___x_707_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__0___redArg(v_head_699_, v___y_693_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v_x_686_);
lean_ctor_set(v___x_702_, 0, v___y_704_);
v___x_707_ = v___x_702_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___y_704_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_x_686_);
v___x_707_ = v_reuseFailAlloc_710_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
v_x_685_ = v_tail_700_;
v_x_686_ = v___x_707_;
goto _start;
}
}
}
else
{
lean_object* v___x_697_; uint8_t v_tag_698_; 
v___x_697_ = l_List_reverse___redArg(v_x_686_);
v_tag_698_ = 0;
struct lean_results_1 _res = {v___x_697_, v_tag_698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1___boxed(lean_object* v_x_712_, lean_object* v_x_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1(v_x_712_, v_x_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0(lean_object* v_thm_727_, lean_object* v_e_728_, lean_object* v_d_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v___x_740_; lean_object* v_mctx_741_; lean_object* v_mvarCounter_742_; lean_object* v_expr_743_; lean_object* v_pattern_744_; lean_object* v_rhs_745_; uint8_t v_perm_746_; uint8_t v___x_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
v___x_740_ = lean_st_ref_get(v___y_736_);
v_mctx_741_ = lean_ctor_get(v___x_740_, 0);
lean_inc_ref(v_mctx_741_);
lean_dec(v___x_740_);
v_mvarCounter_742_ = lean_ctor_get(v_mctx_741_, 3);
lean_inc(v_mvarCounter_742_);
lean_dec_ref(v_mctx_741_);
v_expr_743_ = lean_ctor_get(v_thm_727_, 0);
lean_inc_ref(v_expr_743_);
v_pattern_744_ = lean_ctor_get(v_thm_727_, 1);
lean_inc_ref_n(v_pattern_744_, 2);
v_rhs_745_ = lean_ctor_get(v_thm_727_, 2);
lean_inc_ref(v_rhs_745_);
v_perm_746_ = lean_ctor_get_uint8(v_thm_727_, sizeof(void*)*4);
v___x_747_ = 1;
lean_inc_ref(v_e_728_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Pattern_match_x3f(v_pattern_744_, v_e_728_, v___x_747_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
if (lean_obj_tag(v___y_748_) == 1)
{
lean_object* v_val_750_; lean_object* v_us_751_; lean_object* v_args_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___y_755_; uint8_t v___y_756_; 
v_val_750_ = lean_ctor_get(v___y_748_, 0);
lean_inc(v_val_750_);
lean_dec_ref_known(v___y_748_, 1);
v_us_751_ = lean_ctor_get(v_val_750_, 0);
lean_inc(v_us_751_);
v_args_752_ = lean_ctor_get(v_val_750_, 1);
lean_inc_ref(v_args_752_);
lean_dec(v_val_750_);
v___x_753_ = lean_array_get_size(v_args_752_);
v___x_754_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__1(v_us_751_, v___x_754_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
if (v___y_756_ == 0)
{
lean_object* v___x_757_; uint8_t v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___y_763_; uint8_t v___y_764_; 
v___x_757_ = lean_unsigned_to_nat(0u);
v___x_758_ = 0;
v___x_759_ = lean_box(0);
v___x_760_ = lean_box(v___x_758_);
v___x_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_761_, 0, v_args_752_);
lean_ctor_set(v___x_761_, 1, v___x_760_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_759_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg(v___x_753_, v_mvarCounter_742_, v_d_729_, v_thm_727_, v___x_757_, v___x_762_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
lean_dec_ref(v_thm_727_);
lean_dec(v_mvarCounter_742_);
if (v___y_764_ == 0)
{
lean_object* v_fst_765_; 
v_fst_765_ = lean_ctor_get(v___y_763_, 0);
if (!lean_is_scalar(v_fst_765_))
{
lean_object* v_val_794_; uint8_t v_tag_795_; 
lean_inc_ref(v_fst_765_);
lean_dec(v___y_763_);
lean_dec(v___y_755_);
lean_dec_ref(v_rhs_745_);
lean_dec_ref(v_pattern_744_);
lean_dec_ref(v_expr_743_);
lean_dec_ref(v_e_728_);
v_val_794_ = lean_ctor_get(v_fst_765_, 0);
lean_inc(v_val_794_);
lean_dec_ref_known(v_fst_765_, 1);
v_tag_795_ = 0;
struct lean_results_1 _res = {v_val_794_, v_tag_795_};
return _res;
}
else
{
lean_object* v_snd_766_; lean_object* v_fst_767_; lean_object* v_snd_768_; lean_object* v_levelParams_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___y_772_; uint8_t v___y_773_; 
v_snd_766_ = lean_ctor_get(v___y_763_, 1);
lean_inc(v_snd_766_);
lean_dec(v___y_763_);
v_fst_767_ = lean_ctor_get(v_snd_766_, 0);
lean_inc(v_fst_767_);
v_snd_768_ = lean_ctor_get(v_snd_766_, 1);
lean_inc(v_snd_768_);
lean_dec(v_snd_766_);
v_levelParams_769_ = lean_ctor_get(v_pattern_744_, 0);
lean_inc(v_levelParams_769_);
lean_inc(v___y_755_);
v___x_770_ = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_mkValue(v_expr_743_, v_pattern_744_, v___y_755_, v_fst_767_);
lean_dec_ref(v_pattern_744_);
v___x_771_ = l_Lean_Expr_instantiateLevelParams(v_rhs_745_, v_levelParams_769_, v___y_755_);
lean_dec(v___y_755_);
lean_dec(v_levelParams_769_);
lean_dec_ref(v_rhs_745_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_771_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
if (v___y_773_ == 0)
{
lean_object* v___y_774_; uint8_t v___y_775_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v___y_772_, v_fst_767_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
if (v___y_775_ == 0)
{
size_t v___x_776_; size_t v___x_777_; uint8_t v___x_778_; 
v___x_776_ = lean_ptr_addr(v_e_728_);
v___x_777_ = lean_ptr_addr(v___y_774_);
v___x_778_ = lean_usize_dec_eq(v___x_776_, v___x_777_);
if (v___x_778_ == 0)
{
lean_object* v___y_779_; uint8_t v___y_780_; 
lean_inc(v___y_774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_Theorem_rewrite_checkPerm(v_perm_746_, v_e_728_, v___y_774_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
uint8_t v___x_781_; 
v___x_781_ = lean_unbox(v___y_779_);
lean_dec(v___y_779_);
if (v___x_781_ == 0)
{
uint8_t v___x_782_; lean_object* v___x_783_; uint8_t v_tag_784_; 
lean_dec(v___y_774_);
lean_dec_ref(v___x_770_);
v___x_782_ = lean_unbox(v_snd_768_);
lean_dec(v_snd_768_);
v___x_783_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___x_782_);
v_tag_784_ = 0;
struct lean_results_1 _res = {v___x_783_, v_tag_784_};
return _res;
}
else
{
lean_object* v___x_785_; uint8_t v___x_786_; uint8_t v_tag_787_; 
v___x_785_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_785_, 0, v___y_774_);
lean_ctor_set(v___x_785_, 1, v___x_770_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*2, v___x_758_);
v___x_786_ = lean_unbox(v_snd_768_);
lean_dec(v_snd_768_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*2 + 1, v___x_786_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_785_, v_tag_787_};
return _res;
}
}
else
{
uint8_t v_tag_788_; 
lean_dec(v___y_774_);
lean_dec_ref(v___x_770_);
lean_dec(v_snd_768_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_779_, v_tag_788_};
return _res;
}
}
else
{
uint8_t v___x_789_; lean_object* v___x_790_; uint8_t v_tag_791_; 
lean_dec(v___y_774_);
lean_dec_ref(v___x_770_);
lean_dec_ref(v_e_728_);
v___x_789_ = lean_unbox(v_snd_768_);
lean_dec(v_snd_768_);
v___x_790_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___x_789_);
v_tag_791_ = 0;
struct lean_results_1 _res = {v___x_790_, v_tag_791_};
return _res;
}
}
else
{
uint8_t v_tag_792_; 
lean_dec_ref(v___x_770_);
lean_dec(v_snd_768_);
lean_dec_ref(v_e_728_);
v_tag_792_ = 1;
struct lean_results_1 _res = {v___y_774_, v_tag_792_};
return _res;
}
}
else
{
uint8_t v_tag_793_; 
lean_dec_ref(v___x_770_);
lean_dec(v_snd_768_);
lean_dec(v_fst_767_);
lean_dec_ref(v_e_728_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_772_, v_tag_793_};
return _res;
}
}
}
else
{
uint8_t v_tag_796_; 
lean_dec(v___y_755_);
lean_dec_ref(v_rhs_745_);
lean_dec_ref(v_pattern_744_);
lean_dec_ref(v_expr_743_);
lean_dec_ref(v_e_728_);
v_tag_796_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_796_};
return _res;
}
}
else
{
uint8_t v_tag_797_; 
lean_dec_ref(v_args_752_);
lean_dec_ref(v_rhs_745_);
lean_dec_ref(v_pattern_744_);
lean_dec_ref(v_expr_743_);
lean_dec(v_mvarCounter_742_);
lean_dec_ref(v_d_729_);
lean_dec_ref(v_e_728_);
lean_dec_ref(v_thm_727_);
v_tag_797_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_797_};
return _res;
}
}
else
{
lean_object* v___x_798_; uint8_t v_tag_799_; 
lean_dec(v___y_748_);
lean_dec_ref(v_rhs_745_);
lean_dec_ref(v_pattern_744_);
lean_dec_ref(v_expr_743_);
lean_dec(v_mvarCounter_742_);
lean_dec_ref(v_d_729_);
lean_dec_ref(v_e_728_);
lean_dec_ref(v_thm_727_);
v___x_798_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___closed__0));
v_tag_799_ = 0;
struct lean_results_1 _res = {v___x_798_, v_tag_799_};
return _res;
}
}
else
{
uint8_t v_tag_800_; 
lean_dec_ref(v_rhs_745_);
lean_dec_ref(v_pattern_744_);
lean_dec_ref(v_expr_743_);
lean_dec(v_mvarCounter_742_);
lean_dec_ref(v_d_729_);
lean_dec_ref(v_e_728_);
lean_dec_ref(v_thm_727_);
v_tag_800_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_800_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___boxed(lean_object* v_thm_801_, lean_object* v_e_802_, lean_object* v_d_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0(v_thm_801_, v_e_802_, v_d_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
return v_res_814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorem_rewrite(lean_object* v_thm_815_, lean_object* v_e_816_, lean_object* v_d_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
lean_object* v___f_828_; uint8_t v___x_829_; 
v___f_828_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_Theorem_rewrite___lam__0___boxed), 13, 3);
lean_closure_set(v___f_828_, 0, v_thm_815_);
lean_closure_set(v___f_828_, 1, v_e_816_);
lean_closure_set(v___f_828_, 2, v_d_817_);
v___x_829_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__6___redArg(v___f_828_, v___x_829_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorem_rewrite___boxed(lean_object* v_thm_832_, lean_object* v_e_833_, lean_object* v_d_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorem_rewrite(v_thm_832_, v_e_833_, v_d_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v_a_843_);
lean_dec_ref(v_a_842_);
lean_dec(v_a_841_);
lean_dec_ref(v_a_840_);
lean_dec(v_a_839_);
lean_dec_ref(v_a_838_);
lean_dec(v_a_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_a_835_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2(lean_object* v_mvarId_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___redArg(v_mvarId_846_, v___y_853_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2___boxed(lean_object* v_mvarId_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2(v_mvarId_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec(v_mvarId_859_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3(lean_object* v_mvarId_871_, lean_object* v_val_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___redArg(v_mvarId_871_, v_val_872_, v___y_879_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3___boxed(lean_object* v_mvarId_885_, lean_object* v_val_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3(v_mvarId_885_, v_val_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec(v___y_887_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5(lean_object* v_upperBound_898_, lean_object* v_mvarCounterSaved_899_, lean_object* v_d_900_, lean_object* v___x_901_, lean_object* v_thm_902_, lean_object* v_inst_903_, lean_object* v_R_904_, lean_object* v_a_905_, lean_object* v_b_906_, lean_object* v_c_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___redArg(v_upperBound_898_, v_mvarCounterSaved_899_, v_d_900_, v_thm_902_, v_a_905_, v_b_906_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5___boxed(lean_object** _args){
lean_object* v_upperBound_920_ = _args[0];
lean_object* v_mvarCounterSaved_921_ = _args[1];
lean_object* v_d_922_ = _args[2];
lean_object* v___x_923_ = _args[3];
lean_object* v_thm_924_ = _args[4];
lean_object* v_inst_925_ = _args[5];
lean_object* v_R_926_ = _args[6];
lean_object* v_a_927_ = _args[7];
lean_object* v_b_928_ = _args[8];
lean_object* v_c_929_ = _args[9];
lean_object* v___y_930_ = _args[10];
lean_object* v___y_931_ = _args[11];
lean_object* v___y_932_ = _args[12];
lean_object* v___y_933_ = _args[13];
lean_object* v___y_934_ = _args[14];
lean_object* v___y_935_ = _args[15];
lean_object* v___y_936_ = _args[16];
lean_object* v___y_937_ = _args[17];
lean_object* v___y_938_ = _args[18];
lean_object* v___y_939_ = _args[19];
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__5(v_upperBound_920_, v_mvarCounterSaved_921_, v_d_922_, v___x_923_, v_thm_924_, v_inst_925_, v_R_926_, v_a_927_, v_b_928_, v_c_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v_thm_924_);
lean_dec(v___x_923_);
lean_dec(v_mvarCounterSaved_921_);
lean_dec(v_upperBound_920_);
return v_res_940_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2(lean_object* v_00_u03b2_941_, lean_object* v_x_942_, lean_object* v_x_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___redArg(v_x_942_, v_x_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2___boxed(lean_object* v_00_u03b2_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
uint8_t v_res_948_; lean_object* v_r_949_; 
v_res_948_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2(v_00_u03b2_945_, v_x_946_, v_x_947_);
lean_dec(v_x_947_);
lean_dec_ref(v_x_946_);
v_r_949_ = lean_box(v_res_948_);
return v_r_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4(lean_object* v_00_u03b2_950_, lean_object* v_x_951_, lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4___redArg(v_x_951_, v_x_952_, v_x_953_);
return v___x_954_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_955_, lean_object* v_x_956_, size_t v_x_957_, lean_object* v_x_958_){
_start:
{
uint8_t v___x_959_; 
v___x_959_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___redArg(v_x_956_, v_x_957_, v_x_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b2_960_, lean_object* v_x_961_, lean_object* v_x_962_, lean_object* v_x_963_){
_start:
{
size_t v_x_40114__boxed_964_; uint8_t v_res_965_; lean_object* v_r_966_; 
v_x_40114__boxed_964_ = lean_unbox_usize(v_x_962_);
lean_dec(v_x_962_);
v_res_965_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5(v_00_u03b2_960_, v_x_961_, v_x_40114__boxed_964_, v_x_963_);
lean_dec(v_x_963_);
lean_dec_ref(v_x_961_);
v_r_966_ = lean_box(v_res_965_);
return v_r_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8(lean_object* v_00_u03b2_967_, lean_object* v_x_968_, size_t v_x_969_, size_t v_x_970_, lean_object* v_x_971_, lean_object* v_x_972_){
_start:
{
lean_object* v___x_973_; 
v___x_973_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___redArg(v_x_968_, v_x_969_, v_x_970_, v_x_971_, v_x_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8___boxed(lean_object* v_00_u03b2_974_, lean_object* v_x_975_, lean_object* v_x_976_, lean_object* v_x_977_, lean_object* v_x_978_, lean_object* v_x_979_){
_start:
{
size_t v_x_40125__boxed_980_; size_t v_x_40126__boxed_981_; lean_object* v_res_982_; 
v_x_40125__boxed_980_ = lean_unbox_usize(v_x_976_);
lean_dec(v_x_976_);
v_x_40126__boxed_981_ = lean_unbox_usize(v_x_977_);
lean_dec(v_x_977_);
v_res_982_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8(v_00_u03b2_974_, v_x_975_, v_x_40125__boxed_980_, v_x_40126__boxed_981_, v_x_978_, v_x_979_);
return v_res_982_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_983_, lean_object* v_keys_984_, lean_object* v_vals_985_, lean_object* v_heq_986_, lean_object* v_k_987_, uint8_t v_miss_988_, size_t v_i_989_){
_start:
{
uint8_t v___x_990_; 
v___x_990_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___redArg(v_keys_984_, v_k_987_, v_miss_988_, v_i_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03b2_991_, lean_object* v_keys_992_, lean_object* v_vals_993_, lean_object* v_heq_994_, lean_object* v_k_995_, lean_object* v_miss_996_, lean_object* v_i_997_){
_start:
{
uint8_t v_miss_boxed_998_; size_t v_i_boxed_999_; uint8_t v_res_1000_; lean_object* v_r_1001_; 
v_miss_boxed_998_ = lean_unbox(v_miss_996_);
v_i_boxed_999_ = lean_unbox_usize(v_i_997_);
lean_dec(v_i_997_);
v_res_1000_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__2_spec__2_spec__5_spec__8(v_00_u03b2_991_, v_keys_992_, v_vals_993_, v_heq_994_, v_k_995_, v_miss_boxed_998_, v_i_boxed_999_);
lean_dec(v_k_995_);
lean_dec_ref(v_vals_993_);
lean_dec_ref(v_keys_992_);
v_r_1001_ = lean_box(v_res_1000_);
return v_r_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11(lean_object* v_00_u03b2_1002_, lean_object* v_n_1003_, lean_object* v_k_1004_, lean_object* v_v_1005_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11___redArg(v_n_1003_, v_k_1004_, v_v_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12(lean_object* v_00_u03b2_1007_, size_t v_depth_1008_, lean_object* v_keys_1009_, lean_object* v_vals_1010_, lean_object* v_heq_1011_, lean_object* v_i_1012_, lean_object* v_entries_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___redArg(v_depth_1008_, v_keys_1009_, v_vals_1010_, v_i_1012_, v_entries_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12___boxed(lean_object* v_00_u03b2_1015_, lean_object* v_depth_1016_, lean_object* v_keys_1017_, lean_object* v_vals_1018_, lean_object* v_heq_1019_, lean_object* v_i_1020_, lean_object* v_entries_1021_){
_start:
{
size_t v_depth_boxed_1022_; lean_object* v_res_1023_; 
v_depth_boxed_1022_ = lean_unbox_usize(v_depth_1016_);
lean_dec(v_depth_1016_);
v_res_1023_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__12(v_00_u03b2_1015_, v_depth_boxed_1022_, v_keys_1017_, v_vals_1018_, v_heq_1019_, v_i_1020_, v_entries_1021_);
lean_dec_ref(v_vals_1018_);
lean_dec_ref(v_keys_1017_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12(lean_object* v_00_u03b2_1024_, lean_object* v_x_1025_, lean_object* v_x_1026_, lean_object* v_x_1027_, lean_object* v_x_1028_){
_start:
{
lean_object* v___x_1029_; 
v___x_1029_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_Simp_Theorem_rewrite_spec__3_spec__4_spec__8_spec__11_spec__12___redArg(v_x_1025_, v_x_1026_, v_x_1027_, v_x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0(lean_object* v_fst_1030_, lean_object* v_d_1031_, lean_object* v_x_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
return l_Lean_Meta_Sym_Simp_Theorem_rewrite(v_fst_1030_, v_x_1032_, v_d_1031_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0___boxed(lean_object* v_fst_1045_, lean_object* v_d_1046_, lean_object* v_x_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0(v_fst_1045_, v_d_1046_, v_x_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
lean_dec(v___y_1050_);
lean_dec_ref(v___y_1049_);
lean_dec(v___y_1048_);
return v_res_1058_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0(lean_object* v_d_1059_, lean_object* v_e_1060_, lean_object* v_as_1061_, size_t v_sz_1062_, size_t v_i_1063_, lean_object* v_b_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
uint8_t v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1085_; uint8_t v___y_1086_; lean_object* v___y_1089_; uint8_t v___y_1090_; uint8_t v___y_1091_; uint8_t v___y_1092_; lean_object* v___y_1094_; uint8_t v___y_1095_; uint8_t v___y_1096_; lean_object* v___y_1100_; uint8_t v___y_1101_; uint8_t v___x_1103_; 
v___x_1103_ = lean_usize_dec_lt(v_i_1063_, v_sz_1062_);
if (v___x_1103_ == 0)
{
uint8_t v_tag_1104_; 
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v_tag_1104_ = 0;
struct lean_results_1 _res = {v_b_1064_, v_tag_1104_};
return _res;
}
else
{
lean_object* v_a_1105_; lean_object* v_fst_1106_; lean_object* v_snd_1107_; lean_object* v_snd_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1144_; 
v_a_1105_ = lean_array_uget_borrowed(v_as_1061_, v_i_1063_);
v_fst_1106_ = lean_ctor_get(v_a_1105_, 0);
v_snd_1107_ = lean_ctor_get(v_a_1105_, 1);
v_snd_1108_ = lean_ctor_get(v_b_1064_, 1);
v_isSharedCheck_1144_ = !lean_is_exclusive(v_b_1064_);
if (v_isSharedCheck_1144_ == 0)
{
lean_object* v_unused_1145_; 
v_unused_1145_ = lean_ctor_get(v_b_1064_, 0);
lean_dec(v_unused_1145_);
v___x_1110_ = v_b_1064_;
v_isShared_1111_ = v_isSharedCheck_1144_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_snd_1108_);
lean_dec(v_b_1064_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1144_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1112_; lean_object* v___y_1114_; uint8_t v_done_1115_; uint8_t v___y_1116_; lean_object* v_result_1127_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_1112_ = lean_box(0);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = lean_nat_dec_eq(v_snd_1107_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___f_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
lean_inc_ref(v_d_1059_);
lean_inc(v_fst_1106_);
v___f_1137_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___lam__0___boxed), 13, 2);
lean_closure_set(v___f_1137_, 0, v_fst_1106_);
lean_closure_set(v___f_1137_, 1, v_d_1059_);
lean_inc_ref(v_e_1060_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpOverApplied(v_e_1060_, v_snd_1107_, v___f_1137_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
v_result_1127_ = v___y_1138_;
goto v___jp_1126_;
}
else
{
uint8_t v_tag_1140_; 
lean_del_object(v___x_1110_);
lean_dec(v_snd_1108_);
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1140_};
return _res;
}
}
else
{
lean_object* v___y_1141_; uint8_t v___y_1142_; 
lean_inc_ref(v_d_1059_);
lean_inc_ref(v_e_1060_);
lean_inc(v_fst_1106_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorem_rewrite(v_fst_1106_, v_e_1060_, v_d_1059_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v___y_1141_ = _res.v0;
v___y_1142_ = _res.v1;
}
if (v___y_1142_ == 0)
{
v_result_1127_ = v___y_1141_;
goto v___jp_1126_;
}
else
{
uint8_t v_tag_1143_; 
lean_del_object(v___x_1110_);
lean_dec(v_snd_1108_);
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v_tag_1143_ = 1;
struct lean_results_1 _res = {v___y_1141_, v_tag_1143_};
return _res;
}
}
v___jp_1113_:
{
if (v_done_1115_ == 0)
{
lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_dec_ref(v___y_1114_);
v___x_1117_ = lean_box(v___y_1116_);
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 1, v___x_1117_);
lean_ctor_set(v___x_1110_, 0, v___x_1112_);
v___x_1119_ = v___x_1110_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v___x_1112_);
lean_ctor_set(v_reuseFailAlloc_1124_, 1, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
size_t v___x_1120_; size_t v___x_1121_; 
v___x_1120_ = ((size_t)1ULL);
v___x_1121_ = lean_usize_add(v_i_1063_, v___x_1120_);
v_i_1063_ = v___x_1121_;
v_b_1064_ = v___x_1119_;
goto _start;
}
}
else
{
uint8_t v___x_1125_; 
lean_del_object(v___x_1110_);
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v___x_1125_ = 0;
v___y_1094_ = v___y_1114_;
v___y_1095_ = v___y_1116_;
v___y_1096_ = v___x_1125_;
goto v___jp_1093_;
}
}
v___jp_1126_:
{
uint8_t v___x_1128_; 
v___x_1128_ = lean_unbox(v_snd_1108_);
if (v___x_1128_ == 0)
{
lean_dec(v_snd_1108_);
if (lean_ptr_tag(v_result_1127_) == 0)
{
uint8_t v_done_1129_; uint8_t v_contextDependent_1130_; 
v_done_1129_ = lean_ctor_get_uint8(v_result_1127_, 0);
v_contextDependent_1130_ = lean_ctor_get_uint8(v_result_1127_, 1);
v___y_1114_ = v_result_1127_;
v_done_1115_ = v_done_1129_;
v___y_1116_ = v_contextDependent_1130_;
goto v___jp_1113_;
}
else
{
uint8_t v_contextDependent_1131_; 
lean_del_object(v___x_1110_);
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v_contextDependent_1131_ = lean_ctor_get_uint8(v_result_1127_, sizeof(void*)*2 + 1);
v___y_1100_ = v_result_1127_;
v___y_1101_ = v_contextDependent_1131_;
goto v___jp_1099_;
}
}
else
{
if (lean_ptr_tag(v_result_1127_) == 0)
{
uint8_t v_done_1132_; uint8_t v___x_1133_; 
v_done_1132_ = lean_ctor_get_uint8(v_result_1127_, 0);
v___x_1133_ = lean_unbox(v_snd_1108_);
lean_dec(v_snd_1108_);
v___y_1114_ = v_result_1127_;
v_done_1115_ = v_done_1132_;
v___y_1116_ = v___x_1133_;
goto v___jp_1113_;
}
else
{
uint8_t v___x_1134_; 
lean_del_object(v___x_1110_);
lean_dec_ref(v_e_1060_);
lean_dec_ref(v_d_1059_);
v___x_1134_ = lean_unbox(v_snd_1108_);
lean_dec(v_snd_1108_);
v___y_1100_ = v_result_1127_;
v___y_1101_ = v___x_1134_;
goto v___jp_1099_;
}
}
}
}
}
v___jp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; uint8_t v_tag_1083_; 
v___x_1078_ = lean_box(v___y_1076_);
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___y_1077_);
lean_ctor_set(v___x_1079_, 1, v___x_1078_);
v___x_1080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
v___x_1081_ = lean_box(v___y_1076_);
v___x_1082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1080_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
v_tag_1083_ = 0;
struct lean_results_1 _res = {v___x_1082_, v_tag_1083_};
return _res;
}
v___jp_1084_:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1085_);
v___y_1076_ = v___y_1086_;
v___y_1077_ = v___x_1087_;
goto v___jp_1075_;
}
v___jp_1088_:
{
if (v___y_1092_ == 0)
{
v___y_1085_ = v___y_1089_;
v___y_1086_ = v___y_1090_;
goto v___jp_1084_;
}
else
{
if (v___y_1091_ == 0)
{
v___y_1076_ = v___y_1090_;
v___y_1077_ = v___y_1089_;
goto v___jp_1075_;
}
else
{
v___y_1085_ = v___y_1089_;
v___y_1086_ = v___y_1090_;
goto v___jp_1084_;
}
}
}
v___jp_1093_:
{
if (v___y_1095_ == 0)
{
v___y_1076_ = v___y_1095_;
v___y_1077_ = v___y_1094_;
goto v___jp_1075_;
}
else
{
if (lean_ptr_tag(v___y_1094_) == 0)
{
uint8_t v_contextDependent_1097_; 
v_contextDependent_1097_ = lean_ctor_get_uint8(v___y_1094_, 1);
v___y_1089_ = v___y_1094_;
v___y_1090_ = v___y_1095_;
v___y_1091_ = v___y_1096_;
v___y_1092_ = v_contextDependent_1097_;
goto v___jp_1088_;
}
else
{
uint8_t v_contextDependent_1098_; 
v_contextDependent_1098_ = lean_ctor_get_uint8(v___y_1094_, sizeof(void*)*2 + 1);
v___y_1089_ = v___y_1094_;
v___y_1090_ = v___y_1095_;
v___y_1091_ = v___y_1096_;
v___y_1092_ = v_contextDependent_1098_;
goto v___jp_1088_;
}
}
}
v___jp_1099_:
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
v___y_1094_ = v___y_1100_;
v___y_1095_ = v___y_1101_;
v___y_1096_ = v___x_1102_;
goto v___jp_1093_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0___boxed(lean_object* v_d_1146_, lean_object* v_e_1147_, lean_object* v_as_1148_, lean_object* v_sz_1149_, lean_object* v_i_1150_, lean_object* v_b_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
size_t v_sz_boxed_1162_; size_t v_i_boxed_1163_; lean_object* v_res_1164_; 
v_sz_boxed_1162_ = lean_unbox_usize(v_sz_1149_);
lean_dec(v_sz_1149_);
v_i_boxed_1163_ = lean_unbox_usize(v_i_1150_);
lean_dec(v_i_1150_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0(v_d_1146_, v_e_1147_, v_as_1148_, v_sz_boxed_1162_, v_i_boxed_1163_, v_b_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v_as_1148_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing(lean_object* v_candidates_1165_, lean_object* v_e_1166_, lean_object* v_d_1167_, uint8_t v_anyCD_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; size_t v_sz_1182_; size_t v___x_1183_; lean_object* v___y_1184_; uint8_t v___y_1185_; 
v___x_1179_ = lean_box(0);
v___x_1180_ = lean_box(v_anyCD_1168_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v_sz_1182_ = lean_array_size(v_candidates_1165_);
v___x_1183_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing_spec__0(v_d_1167_, v_e_1166_, v_candidates_1165_, v_sz_1182_, v___x_1183_, v___x_1181_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_);
v___y_1184_ = _res.v0;
v___y_1185_ = _res.v1;
}
if (v___y_1185_ == 0)
{
lean_object* v_fst_1186_; 
v_fst_1186_ = lean_ctor_get(v___y_1184_, 0);
if (!lean_is_scalar(v_fst_1186_))
{
lean_object* v_val_1199_; uint8_t v_tag_1200_; 
lean_inc_ref(v_fst_1186_);
lean_dec(v___y_1184_);
v_val_1199_ = lean_ctor_get(v_fst_1186_, 0);
lean_inc(v_val_1199_);
lean_dec_ref_known(v_fst_1186_, 1);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v_val_1199_, v_tag_1200_};
return _res;
}
else
{
lean_object* v_snd_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1197_; 
v_snd_1187_ = lean_ctor_get(v___y_1184_, 1);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___y_1184_);
if (v_isSharedCheck_1197_ == 0)
{
lean_object* v_unused_1198_; 
v_unused_1198_ = lean_ctor_get(v___y_1184_, 0);
lean_dec(v_unused_1198_);
v___x_1189_ = v___y_1184_;
v_isShared_1190_ = v_isSharedCheck_1197_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_snd_1187_);
lean_dec(v___y_1184_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1197_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
uint8_t v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1194_; 
v___x_1191_ = lean_unbox(v_snd_1187_);
v___x_1192_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___x_1191_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v___x_1192_);
v___x_1194_ = v___x_1189_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1192_);
lean_ctor_set(v_reuseFailAlloc_1196_, 1, v_snd_1187_);
v___x_1194_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
uint8_t v_tag_1195_; 
v_tag_1195_ = 0;
struct lean_results_1 _res = {v___x_1194_, v_tag_1195_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1201_; 
v_tag_1201_ = 1;
struct lean_results_1 _res = {v___y_1184_, v_tag_1201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing___boxed(lean_object* v_candidates_1202_, lean_object* v_e_1203_, lean_object* v_d_1204_, lean_object* v_anyCD_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_){
_start:
{
uint8_t v_anyCD_boxed_1216_; lean_object* v_res_1217_; 
v_anyCD_boxed_1216_ = lean_unbox(v_anyCD_1205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing(v_candidates_1202_, v_e_1203_, v_d_1204_, v_anyCD_boxed_1216_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec(v_a_1214_);
lean_dec_ref(v_a_1213_);
lean_dec(v_a_1212_);
lean_dec_ref(v_a_1211_);
lean_dec(v_a_1210_);
lean_dec_ref(v_a_1209_);
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
lean_dec(v_a_1206_);
lean_dec_ref(v_candidates_1202_);
return v_res_1217_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___redArg(lean_object* v_x_1218_){
_start:
{
uint8_t v___x_1219_; 
v___x_1219_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___redArg___boxed(lean_object* v_x_1220_){
_start:
{
uint8_t v_res_1221_; lean_object* v_r_1222_; 
v_res_1221_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___redArg(v_x_1220_);
lean_dec_ref(v_x_1220_);
v_r_1222_ = lean_box(v_res_1221_);
return v_r_1222_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0(lean_object* v_00_u03b2_1223_, lean_object* v_x_1224_){
_start:
{
uint8_t v___x_1225_; 
v___x_1225_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0___boxed(lean_object* v_00_u03b2_1226_, lean_object* v_x_1227_){
_start:
{
uint8_t v_res_1228_; lean_object* v_r_1229_; 
v_res_1228_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Sym_Simp_Theorems_rewrite_spec__0(v_00_u03b2_1226_, v_x_1227_);
lean_dec_ref(v_x_1227_);
v_r_1229_ = lean_box(v_res_1228_);
return v_r_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object* v_thms_1230_, lean_object* v_d_1231_, lean_object* v_e_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v___x_1243_; lean_object* v_mctx_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; lean_object* v___y_1247_; uint8_t v___y_1248_; 
v___x_1243_ = lean_st_ref_get(v_a_1239_);
v_mctx_1244_ = lean_ctor_get(v___x_1243_, 0);
lean_inc_ref(v_mctx_1244_);
lean_dec(v___x_1243_);
v___x_1245_ = l_Lean_Meta_Sym_Simp_Theorems_getMatchWithExtra(v_thms_1230_, v_mctx_1244_, v_e_1232_);
v___x_1246_ = 0;
lean_inc_ref(v_d_1231_);
lean_inc_ref(v_e_1232_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing(v___x_1245_, v_e_1232_, v_d_1231_, v___x_1246_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
lean_dec_ref(v___x_1245_);
if (v___y_1248_ == 0)
{
lean_object* v_fst_1249_; 
v_fst_1249_ = lean_ctor_get(v___y_1247_, 0);
lean_inc(v_fst_1249_);
if (lean_obj_tag(v_fst_1249_) == 0)
{
uint8_t v_done_1250_; 
v_done_1250_ = lean_ctor_get_uint8(v_fst_1249_, 0);
if (v_done_1250_ == 0)
{
lean_object* v_snd_1251_; lean_object* v_fallback_1252_; uint8_t v___x_1253_; 
v_snd_1251_ = lean_ctor_get(v___y_1247_, 1);
lean_inc(v_snd_1251_);
lean_dec(v___y_1247_);
v_fallback_1252_ = lean_ctor_get(v_thms_1230_, 1);
v___x_1253_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_fallback_1252_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; uint8_t v___x_1255_; lean_object* v___y_1256_; uint8_t v___y_1257_; 
lean_dec_ref_known(v_fst_1249_, 0);
v___x_1254_ = l_Lean_Meta_Sym_Simp_Theorems_getFallbackMatchWithExtra(v_thms_1230_, v_mctx_1244_, v_e_1232_);
lean_dec_ref(v_mctx_1244_);
v___x_1255_ = lean_unbox(v_snd_1251_);
lean_dec(v_snd_1251_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Rewrite_0__Lean_Meta_Sym_Simp_rewriteUsing(v___x_1254_, v_e_1232_, v_d_1231_, v___x_1255_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_);
v___y_1256_ = _res.v0;
v___y_1257_ = _res.v1;
}
lean_dec_ref(v___x_1254_);
if (v___y_1257_ == 0)
{
lean_object* v_fst_1258_; uint8_t v_tag_1259_; 
v_fst_1258_ = lean_ctor_get(v___y_1256_, 0);
lean_inc(v_fst_1258_);
lean_dec(v___y_1256_);
v_tag_1259_ = 0;
struct lean_results_1 _res = {v_fst_1258_, v_tag_1259_};
return _res;
}
else
{
uint8_t v_tag_1260_; 
v_tag_1260_ = 1;
struct lean_results_1 _res = {v___y_1256_, v_tag_1260_};
return _res;
}
}
else
{
uint8_t v_tag_1261_; 
lean_dec(v_snd_1251_);
lean_dec_ref(v_mctx_1244_);
lean_dec_ref(v_e_1232_);
lean_dec_ref(v_d_1231_);
v_tag_1261_ = 0;
struct lean_results_1 _res = {v_fst_1249_, v_tag_1261_};
return _res;
}
}
else
{
uint8_t v_tag_1262_; 
lean_dec(v___y_1247_);
lean_dec_ref(v_mctx_1244_);
lean_dec_ref(v_e_1232_);
lean_dec_ref(v_d_1231_);
v_tag_1262_ = 0;
struct lean_results_1 _res = {v_fst_1249_, v_tag_1262_};
return _res;
}
}
else
{
uint8_t v_tag_1263_; 
lean_dec(v___y_1247_);
lean_dec_ref(v_mctx_1244_);
lean_dec_ref(v_e_1232_);
lean_dec_ref(v_d_1231_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v_fst_1249_, v_tag_1263_};
return _res;
}
}
else
{
uint8_t v_tag_1264_; 
lean_dec_ref(v_mctx_1244_);
lean_dec_ref(v_e_1232_);
lean_dec_ref(v_d_1231_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1247_, v_tag_1264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed(lean_object* v_thms_1265_, lean_object* v_d_1266_, lean_object* v_e_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_){
_start:
{
lean_object* v_res_1278_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_thms_1265_, v_d_1266_, v_e_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_);
v_res_1278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1278_, 0, _res.v0);
}
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec(v_a_1270_);
lean_dec_ref(v_a_1269_);
lean_dec(v_a_1268_);
lean_dec_ref(v_thms_1265_);
return v_res_1278_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ACLt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ACLt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* initialize_Lean_Meta_ACLt(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ACLt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
}
#ifdef __cplusplus
}
#endif
