// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Anchor
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.MarkNestedSubsingletons import Init.Omega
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t l_Lean_Name_isInaccessibleUserName(lean_object*);
uint8_t l_Lean_Name_isImplementationDetail(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t l_Lean_Name_isInternal(lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t l_Lean_Meta_isMatcherCore(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isMarkedSubsingletonConst(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint64_t l_Lean_Literal_hash(lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
lean_object* l_instDecidableEqUInt64___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_instHashableUInt64___lam__0___boxed(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Meta_Grind_anchorPrefixToString(lean_object*, uint64_t);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_getExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_anchorsEnabled___redArg(lean_object*);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_getAnchor___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_getAnchor___boxed__const__1 = (const lean_object*)&l_Lean_Meta_Grind_getAnchor___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAnchor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAnchor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_AnchorRef_matches(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AnchorRef_matches___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__7_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__2_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__3_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__4_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__8_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableUInt64___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_instHasAnchorExprWithAnchor = (const lean_object*)&l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "anchor"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(168, 155, 228, 98, 168, 72, 115, 174)}};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntax___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntax___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntax(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitInfo_getAnchor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitInfo_getAnchor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(lean_object* v_n_1_){
_start:
{
uint8_t v___x_2_; 
v___x_2_ = l_Lean_Name_hasMacroScopes(v_n_1_);
if (v___x_2_ == 0)
{
uint8_t v___x_3_; 
lean_inc(v_n_1_);
v___x_3_ = l_Lean_Name_isInaccessibleUserName(v_n_1_);
if (v___x_3_ == 0)
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Name_isImplementationDetail(v_n_1_);
if (v___x_4_ == 0)
{
uint8_t v___x_5_; 
v___x_5_ = l_Lean_isPrivateName(v_n_1_);
if (v___x_5_ == 0)
{
uint8_t v___x_6_; 
v___x_6_ = l_Lean_Name_isInternal(v_n_1_);
if (v___x_6_ == 0)
{
if (lean_obj_tag(v_n_1_) == 0)
{
uint64_t v___x_7_; 
v___x_7_ = 1723ULL;
return v___x_7_;
}
else
{
uint64_t v_hash_8_; 
v_hash_8_ = lean_ctor_get_uint64(v_n_1_, sizeof(void*)*2);
lean_dec(v_n_1_);
return v_hash_8_;
}
}
else
{
uint64_t v___x_9_; 
lean_dec(v_n_1_);
v___x_9_ = 0ULL;
return v___x_9_;
}
}
else
{
lean_object* v___x_10_; 
v___x_10_ = l_Lean_privateToUserName(v_n_1_);
if (lean_obj_tag(v___x_10_) == 0)
{
uint64_t v___x_11_; 
v___x_11_ = 1723ULL;
return v___x_11_;
}
else
{
uint64_t v_hash_12_; 
v_hash_12_ = lean_ctor_get_uint64(v___x_10_, sizeof(void*)*2);
lean_dec(v___x_10_);
return v_hash_12_;
}
}
}
else
{
uint64_t v___x_13_; 
lean_dec(v_n_1_);
v___x_13_ = 0ULL;
return v___x_13_;
}
}
else
{
uint64_t v___x_14_; 
lean_dec(v_n_1_);
v___x_14_ = 0ULL;
return v___x_14_;
}
}
else
{
uint64_t v___x_15_; 
lean_dec(v_n_1_);
v___x_15_ = 0ULL;
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName___boxed(lean_object* v_n_16_){
_start:
{
uint64_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(v_n_16_);
v_r_18_ = lean_box_uint64(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(uint64_t v_a_19_, uint64_t v_b_20_){
_start:
{
uint64_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 0ULL;
v___x_22_ = lean_uint64_dec_eq(v_a_19_, v___x_21_);
if (v___x_22_ == 0)
{
uint8_t v___x_23_; 
v___x_23_ = lean_uint64_dec_eq(v_b_20_, v___x_21_);
if (v___x_23_ == 0)
{
uint64_t v___x_24_; 
v___x_24_ = lean_uint64_mix_hash(v_a_19_, v_b_20_);
return v___x_24_;
}
else
{
return v_a_19_;
}
}
else
{
return v_b_20_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix___boxed(lean_object* v_a_25_, lean_object* v_b_26_){
_start:
{
uint64_t v_a_boxed_27_; uint64_t v_b_boxed_28_; uint64_t v_res_29_; lean_object* v_r_30_; 
v_a_boxed_27_ = lean_unbox_uint64(v_a_25_);
lean_dec_ref(v_a_25_);
v_b_boxed_28_ = lean_unbox_uint64(v_b_26_);
lean_dec_ref(v_b_26_);
v_res_29_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v_a_boxed_27_, v_b_boxed_28_);
v_r_30_ = lean_box_uint64(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg(lean_object* v_declName_31_, lean_object* v___y_32_){
_start:
{
lean_object* v___x_34_; lean_object* v_env_35_; uint8_t v___x_36_; uint8_t v_tag_37_; lean_object* v___x_38_; 
v___x_34_ = lean_st_ref_get(v___y_32_);
v_env_35_ = lean_ctor_get(v___x_34_, 0);
lean_inc_ref(v_env_35_);
lean_dec(v___x_34_);
v___x_36_ = l_Lean_Meta_isMatcherCore(v_env_35_, v_declName_31_);
lean_dec_ref(v_env_35_);
v_tag_37_ = 0;
v___x_38_ = lean_box(v___x_36_);
struct lean_results_1 _res = {v___x_38_, v_tag_37_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg___boxed(lean_object* v_declName_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg(v_declName_39_, v___y_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec(v___y_40_);
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4(lean_object* v_declName_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
return l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg(v_declName_43_, v___y_52_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___boxed(lean_object* v_declName_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4(v_declName_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_x_68_, lean_object* v_x_69_, lean_object* v_x_70_, lean_object* v_x_71_){
_start:
{
lean_object* v_ks_72_; lean_object* v_vs_73_; lean_object* v___x_75_; uint8_t v_isShared_76_; uint8_t v_isSharedCheck_99_; 
v_ks_72_ = lean_ctor_get(v_x_68_, 0);
v_vs_73_ = lean_ctor_get(v_x_68_, 1);
v_isSharedCheck_99_ = !lean_is_exclusive(v_x_68_);
if (v_isSharedCheck_99_ == 0)
{
v___x_75_ = v_x_68_;
v_isShared_76_ = v_isSharedCheck_99_;
goto v_resetjp_74_;
}
else
{
lean_inc(v_vs_73_);
lean_inc(v_ks_72_);
lean_dec(v_x_68_);
v___x_75_ = lean_box(0);
v_isShared_76_ = v_isSharedCheck_99_;
goto v_resetjp_74_;
}
v_resetjp_74_:
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = lean_array_get_size(v_ks_72_);
v___x_78_ = lean_nat_dec_lt(v_x_69_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_82_; 
lean_dec(v_x_69_);
v___x_79_ = lean_array_push(v_ks_72_, v_x_70_);
v___x_80_ = lean_array_push(v_vs_73_, v_x_71_);
if (v_isShared_76_ == 0)
{
lean_ctor_set(v___x_75_, 1, v___x_80_);
lean_ctor_set(v___x_75_, 0, v___x_79_);
v___x_82_ = v___x_75_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v___x_80_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
else
{
lean_object* v_k_x27_84_; size_t v___x_85_; size_t v___x_86_; uint8_t v___x_87_; 
v_k_x27_84_ = lean_array_fget_borrowed(v_ks_72_, v_x_69_);
v___x_85_ = lean_ptr_addr(v_x_70_);
v___x_86_ = lean_ptr_addr(v_k_x27_84_);
v___x_87_ = lean_usize_dec_eq(v___x_85_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_89_; 
if (v_isShared_76_ == 0)
{
v___x_89_ = v___x_75_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_ks_72_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_vs_73_);
v___x_89_ = v_reuseFailAlloc_93_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(1u);
v___x_91_ = lean_nat_add(v_x_69_, v___x_90_);
lean_dec(v_x_69_);
v_x_68_ = v___x_89_;
v_x_69_ = v___x_91_;
goto _start;
}
}
else
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_94_ = lean_array_fset(v_ks_72_, v_x_69_, v_x_70_);
v___x_95_ = lean_array_fset(v_vs_73_, v_x_69_, v_x_71_);
lean_dec(v_x_69_);
if (v_isShared_76_ == 0)
{
lean_ctor_set(v___x_75_, 1, v___x_95_);
lean_ctor_set(v___x_75_, 0, v___x_94_);
v___x_97_ = v___x_75_;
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
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2___redArg(lean_object* v_n_100_, lean_object* v_k_101_, lean_object* v_v_102_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6___redArg(v_n_100_, v___x_103_, v_k_101_, v_v_102_);
return v___x_104_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(lean_object* v_x_106_, size_t v_x_107_, size_t v_x_108_, lean_object* v_x_109_, lean_object* v_x_110_){
_start:
{
if (lean_ptr_tag(v_x_106_) == 0)
{
lean_object* v_es_111_; size_t v___x_112_; size_t v___x_113_; lean_object* v_j_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_es_111_ = lean_ctor_get(v_x_106_, 0);
v___x_112_ = ((size_t)31ULL);
v___x_113_ = lean_usize_land(v_x_107_, v___x_112_);
v_j_114_ = lean_usize_to_nat(v___x_113_);
v___x_115_ = lean_array_get_size(v_es_111_);
v___x_116_ = lean_nat_dec_lt(v_j_114_, v___x_115_);
if (v___x_116_ == 0)
{
lean_dec(v_j_114_);
lean_dec(v_x_110_);
lean_dec_ref(v_x_109_);
return v_x_106_;
}
else
{
lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_158_; 
lean_inc_ref(v_es_111_);
v_isSharedCheck_158_ = !lean_is_exclusive(v_x_106_);
if (v_isSharedCheck_158_ == 0)
{
lean_object* v_unused_159_; 
v_unused_159_ = lean_ctor_get(v_x_106_, 0);
lean_dec(v_unused_159_);
v___x_118_ = v_x_106_;
v_isShared_119_ = v_isSharedCheck_158_;
goto v_resetjp_117_;
}
else
{
lean_dec(v_x_106_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_158_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v_xs_120_; lean_object* v_v_121_; lean_object* v___x_122_; lean_object* v_xs_x27_123_; lean_object* v___y_125_; 
v_xs_120_ = lean_ensure_exclusive_array(v_es_111_);
v_v_121_ = lean_array_fget_borrowed(v_xs_120_, v_j_114_);
v___x_122_ = lean_box(0);
v_xs_x27_123_ = lean_array_fset_exclusive_no_dec(v_xs_120_, v_j_114_, v___x_122_);
switch(lean_obj_tag(v_v_121_))
{
case 0:
{
lean_object* v_key_130_; lean_object* v_val_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_143_; 
v_key_130_ = lean_ctor_get(v_v_121_, 0);
v_val_131_ = lean_ctor_get(v_v_121_, 1);
v_isSharedCheck_143_ = !lean_is_exclusive(v_v_121_);
if (v_isSharedCheck_143_ == 0)
{
v___x_133_ = v_v_121_;
v_isShared_134_ = v_isSharedCheck_143_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_val_131_);
lean_inc(v_key_130_);
lean_dec(v_v_121_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_143_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
size_t v___x_135_; size_t v___x_136_; uint8_t v___x_137_; 
v___x_135_ = lean_ptr_addr(v_x_109_);
v___x_136_ = lean_ptr_addr(v_key_130_);
v___x_137_ = lean_usize_dec_eq(v___x_135_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_139_; 
lean_del_object(v___x_133_);
v___x_138_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_130_, v_val_131_, v_x_109_, v_x_110_);
v___x_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
v___y_125_ = v___x_139_;
goto v___jp_124_;
}
else
{
lean_object* v___x_141_; 
lean_dec(v_val_131_);
lean_dec(v_key_130_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v_x_110_);
lean_ctor_set(v___x_133_, 0, v_x_109_);
v___x_141_ = v___x_133_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_x_109_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v_x_110_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
v___y_125_ = v___x_141_;
goto v___jp_124_;
}
}
}
}
case 1:
{
lean_object* v_node_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_156_; 
v_node_144_ = lean_ctor_get(v_v_121_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v_v_121_);
if (v_isSharedCheck_156_ == 0)
{
v___x_146_ = v_v_121_;
v_isShared_147_ = v_isSharedCheck_156_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_node_144_);
lean_dec(v_v_121_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_156_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
size_t v___x_148_; size_t v___x_149_; size_t v___x_150_; size_t v___x_151_; lean_object* v___x_152_; lean_object* v___x_154_; 
v___x_148_ = ((size_t)5ULL);
v___x_149_ = lean_usize_shift_right(v_x_107_, v___x_148_);
v___x_150_ = ((size_t)1ULL);
v___x_151_ = lean_usize_add(v_x_108_, v___x_150_);
v___x_152_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(v_node_144_, v___x_149_, v___x_151_, v_x_109_, v_x_110_);
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 0, v___x_152_);
v___x_154_ = v___x_146_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v___x_152_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
v___y_125_ = v___x_154_;
goto v___jp_124_;
}
}
}
case 2:
{
lean_object* v___x_157_; 
v___x_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_157_, 0, v_x_109_);
lean_ctor_set(v___x_157_, 1, v_x_110_);
v___y_125_ = v___x_157_;
goto v___jp_124_;
}
default: LEAN_UNREACHABLE();
}
v___jp_124_:
{
lean_object* v___x_126_; lean_object* v___x_128_; 
v___x_126_ = lean_array_fset(v_xs_x27_123_, v_j_114_, v___y_125_);
lean_dec(v_j_114_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 0, v___x_126_);
v___x_128_ = v___x_118_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_126_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
}
}
else
{
lean_object* v_ks_160_; lean_object* v_vs_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_179_; 
v_ks_160_ = lean_ctor_get(v_x_106_, 0);
v_vs_161_ = lean_ctor_get(v_x_106_, 1);
v_isSharedCheck_179_ = !lean_is_exclusive(v_x_106_);
if (v_isSharedCheck_179_ == 0)
{
v___x_163_ = v_x_106_;
v_isShared_164_ = v_isSharedCheck_179_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_vs_161_);
lean_inc(v_ks_160_);
lean_dec(v_x_106_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_179_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_166_; 
if (v_isShared_164_ == 0)
{
v___x_166_ = v___x_163_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_ks_160_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_vs_161_);
v___x_166_ = v_reuseFailAlloc_178_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v_newNode_167_; size_t v___x_168_; uint8_t v___x_169_; 
v_newNode_167_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2___redArg(v___x_166_, v_x_109_, v_x_110_);
v___x_168_ = ((size_t)7ULL);
v___x_169_ = lean_usize_dec_le(v___x_168_, v_x_108_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_170_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_167_);
v___x_171_ = lean_unsigned_to_nat(4u);
v___x_172_ = lean_nat_dec_lt(v___x_170_, v___x_171_);
lean_dec(v___x_170_);
if (v___x_172_ == 0)
{
lean_object* v_ks_173_; lean_object* v_vs_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v_ks_173_ = lean_ctor_get(v_newNode_167_, 0);
lean_inc_ref(v_ks_173_);
v_vs_174_ = lean_ctor_get(v_newNode_167_, 1);
lean_inc_ref(v_vs_174_);
lean_dec_ref(v_newNode_167_);
v___x_175_ = lean_unsigned_to_nat(0u);
v___x_176_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___closed__0);
v___x_177_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg(v_x_108_, v_ks_173_, v_vs_174_, v___x_175_, v___x_176_);
lean_dec_ref(v_vs_174_);
lean_dec_ref(v_ks_173_);
return v___x_177_;
}
else
{
return v_newNode_167_;
}
}
else
{
return v_newNode_167_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg(size_t v_depth_180_, lean_object* v_keys_181_, lean_object* v_vals_182_, lean_object* v_i_183_, lean_object* v_entries_184_){
_start:
{
lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_185_ = lean_array_get_size(v_keys_181_);
v___x_186_ = lean_nat_dec_lt(v_i_183_, v___x_185_);
if (v___x_186_ == 0)
{
lean_dec(v_i_183_);
return v_entries_184_;
}
else
{
lean_object* v_k_187_; lean_object* v_v_188_; size_t v___x_189_; size_t v___x_190_; size_t v___x_191_; uint64_t v___x_192_; size_t v_h_193_; size_t v___x_194_; lean_object* v___x_195_; size_t v___x_196_; size_t v___x_197_; size_t v___x_198_; size_t v_h_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v_k_187_ = lean_array_fget_borrowed(v_keys_181_, v_i_183_);
v_v_188_ = lean_array_fget_borrowed(v_vals_182_, v_i_183_);
v___x_189_ = lean_ptr_addr(v_k_187_);
v___x_190_ = ((size_t)3ULL);
v___x_191_ = lean_usize_shift_right(v___x_189_, v___x_190_);
v___x_192_ = lean_usize_to_uint64(v___x_191_);
v_h_193_ = lean_uint64_to_usize(v___x_192_);
v___x_194_ = ((size_t)5ULL);
v___x_195_ = lean_unsigned_to_nat(1u);
v___x_196_ = ((size_t)1ULL);
v___x_197_ = lean_usize_sub(v_depth_180_, v___x_196_);
v___x_198_ = lean_usize_mul(v___x_194_, v___x_197_);
v_h_199_ = lean_usize_shift_right(v_h_193_, v___x_198_);
v___x_200_ = lean_nat_add(v_i_183_, v___x_195_);
lean_dec(v_i_183_);
lean_inc(v_v_188_);
lean_inc(v_k_187_);
v___x_201_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(v_entries_184_, v_h_199_, v_depth_180_, v_k_187_, v_v_188_);
v_i_183_ = v___x_200_;
v_entries_184_ = v___x_201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_depth_203_, lean_object* v_keys_204_, lean_object* v_vals_205_, lean_object* v_i_206_, lean_object* v_entries_207_){
_start:
{
size_t v_depth_boxed_208_; lean_object* v_res_209_; 
v_depth_boxed_208_ = lean_unbox_usize(v_depth_203_);
lean_dec(v_depth_203_);
v_res_209_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg(v_depth_boxed_208_, v_keys_204_, v_vals_205_, v_i_206_, v_entries_207_);
lean_dec_ref(v_vals_205_);
lean_dec_ref(v_keys_204_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg___boxed(lean_object* v_x_210_, lean_object* v_x_211_, lean_object* v_x_212_, lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
size_t v_x_29682__boxed_215_; size_t v_x_29683__boxed_216_; lean_object* v_res_217_; 
v_x_29682__boxed_215_ = lean_unbox_usize(v_x_211_);
lean_dec(v_x_211_);
v_x_29683__boxed_216_ = lean_unbox_usize(v_x_212_);
lean_dec(v_x_212_);
v_res_217_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(v_x_210_, v_x_29682__boxed_215_, v_x_29683__boxed_216_, v_x_213_, v_x_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0___redArg(lean_object* v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; uint64_t v___x_224_; size_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; 
v___x_221_ = lean_ptr_addr(v_x_219_);
v___x_222_ = ((size_t)3ULL);
v___x_223_ = lean_usize_shift_right(v___x_221_, v___x_222_);
v___x_224_ = lean_usize_to_uint64(v___x_223_);
v___x_225_ = lean_uint64_to_usize(v___x_224_);
v___x_226_ = ((size_t)1ULL);
v___x_227_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(v_x_218_, v___x_225_, v___x_226_, v_x_219_, v_x_220_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg(lean_object* v_keys_228_, lean_object* v_vals_229_, lean_object* v_k_230_, lean_object* v_miss_231_, size_t v_i_232_){
_start:
{
size_t v___x_233_; uint8_t v___x_234_; 
v___x_233_ = lean_array_size(v_keys_228_);
v___x_234_ = lean_usize_dec_lt(v_i_232_, v___x_233_);
if (v___x_234_ == 0)
{
lean_inc(v_miss_231_);
return v_miss_231_;
}
else
{
lean_object* v_key_235_; size_t v___x_236_; size_t v___x_237_; uint8_t v___x_238_; 
v_key_235_ = lean_array_uget_borrowed(v_keys_228_, v_i_232_);
v___x_236_ = lean_ptr_addr(v_k_230_);
v___x_237_ = lean_ptr_addr(v_key_235_);
v___x_238_ = lean_usize_dec_eq(v___x_236_, v___x_237_);
if (v___x_238_ == 0)
{
size_t v___x_239_; size_t v___x_240_; 
v___x_239_ = ((size_t)1ULL);
v___x_240_ = lean_usize_add(v_i_232_, v___x_239_);
v_i_232_ = v___x_240_;
goto _start;
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_array_uget_borrowed(v_vals_229_, v_i_232_);
lean_inc(v___x_242_);
v___x_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
return v___x_243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg___boxed(lean_object* v_keys_244_, lean_object* v_vals_245_, lean_object* v_k_246_, lean_object* v_miss_247_, lean_object* v_i_248_){
_start:
{
size_t v_i_boxed_249_; lean_object* v_res_250_; 
v_i_boxed_249_ = lean_unbox_usize(v_i_248_);
lean_dec(v_i_248_);
v_res_250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg(v_keys_244_, v_vals_245_, v_k_246_, v_miss_247_, v_i_boxed_249_);
lean_dec(v_miss_247_);
lean_dec_ref(v_k_246_);
lean_dec_ref(v_vals_245_);
lean_dec_ref(v_keys_244_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg(lean_object* v_x_251_, size_t v_x_252_, lean_object* v_x_253_){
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
lean_object* v_key_260_; lean_object* v_val_261_; size_t v___x_262_; size_t v___x_263_; uint8_t v___x_264_; 
v_key_260_ = lean_ctor_get(v___x_259_, 0);
v_val_261_ = lean_ctor_get(v___x_259_, 1);
v___x_262_ = lean_ptr_addr(v_x_253_);
v___x_263_ = lean_ptr_addr(v_key_260_);
v___x_264_ = lean_usize_dec_eq(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
v___x_265_ = lean_box(0);
return v___x_265_;
}
else
{
lean_object* v___x_266_; 
lean_inc(v_val_261_);
v___x_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_266_, 0, v_val_261_);
return v___x_266_;
}
}
case 1:
{
lean_object* v_node_267_; size_t v___x_268_; size_t v___x_269_; 
v_node_267_ = lean_ctor_get(v___x_259_, 0);
v___x_268_ = ((size_t)5ULL);
v___x_269_ = lean_usize_shift_right(v_x_252_, v___x_268_);
v_x_251_ = v_node_267_;
v_x_252_ = v___x_269_;
goto _start;
}
case 2:
{
lean_object* v___x_271_; 
v___x_271_ = lean_box(0);
return v___x_271_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_272_; lean_object* v_vs_273_; lean_object* v___x_274_; size_t v_i_275_; lean_object* v___x_276_; 
v_ks_272_ = lean_ctor_get(v_x_251_, 0);
v_vs_273_ = lean_ctor_get(v_x_251_, 1);
v___x_274_ = lean_box(0);
v_i_275_ = ((size_t)0ULL);
v___x_276_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg(v_ks_272_, v_vs_273_, v_x_253_, v___x_274_, v_i_275_);
return v___x_276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg___boxed(lean_object* v_x_277_, lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
size_t v_x_29883__boxed_280_; lean_object* v_res_281_; 
v_x_29883__boxed_280_ = lean_unbox_usize(v_x_278_);
lean_dec(v_x_278_);
v_res_281_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg(v_x_277_, v_x_29883__boxed_280_, v_x_279_);
lean_dec_ref(v_x_279_);
lean_dec_ref(v_x_277_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg(lean_object* v_x_282_, lean_object* v_x_283_){
_start:
{
size_t v___x_284_; size_t v___x_285_; size_t v___x_286_; uint64_t v___x_287_; size_t v___x_288_; lean_object* v___x_289_; 
v___x_284_ = lean_ptr_addr(v_x_283_);
v___x_285_ = ((size_t)3ULL);
v___x_286_ = lean_usize_shift_right(v___x_284_, v___x_285_);
v___x_287_ = lean_usize_to_uint64(v___x_286_);
v___x_288_ = lean_uint64_to_usize(v___x_287_);
v___x_289_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg(v_x_282_, v___x_288_, v_x_283_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg___boxed(lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg(v_x_290_, v_x_291_);
lean_dec_ref(v_x_291_);
lean_dec_ref(v_x_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg(lean_object* v_keys_293_, lean_object* v_vals_294_, lean_object* v_k_295_, lean_object* v_miss_296_, size_t v_i_297_){
_start:
{
size_t v___x_298_; uint8_t v___x_299_; 
v___x_298_ = lean_array_size(v_keys_293_);
v___x_299_ = lean_usize_dec_lt(v_i_297_, v___x_298_);
if (v___x_299_ == 0)
{
lean_inc(v_miss_296_);
return v_miss_296_;
}
else
{
lean_object* v_key_300_; uint8_t v___x_301_; 
v_key_300_ = lean_array_uget_borrowed(v_keys_293_, v_i_297_);
v___x_301_ = l_Lean_instBEqFVarId_beq(v_k_295_, v_key_300_);
if (v___x_301_ == 0)
{
size_t v___x_302_; size_t v___x_303_; 
v___x_302_ = ((size_t)1ULL);
v___x_303_ = lean_usize_add(v_i_297_, v___x_302_);
v_i_297_ = v___x_303_;
goto _start;
}
else
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_array_uget_borrowed(v_vals_294_, v_i_297_);
lean_inc(v___x_305_);
v___x_306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
return v___x_306_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg___boxed(lean_object* v_keys_307_, lean_object* v_vals_308_, lean_object* v_k_309_, lean_object* v_miss_310_, lean_object* v_i_311_){
_start:
{
size_t v_i_boxed_312_; lean_object* v_res_313_; 
v_i_boxed_312_ = lean_unbox_usize(v_i_311_);
lean_dec(v_i_311_);
v_res_313_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg(v_keys_307_, v_vals_308_, v_k_309_, v_miss_310_, v_i_boxed_312_);
lean_dec(v_miss_310_);
lean_dec(v_k_309_);
lean_dec_ref(v_vals_308_);
lean_dec_ref(v_keys_307_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg(lean_object* v_x_314_, size_t v_x_315_, lean_object* v_x_316_){
_start:
{
if (lean_ptr_tag(v_x_314_) == 0)
{
lean_object* v_es_317_; lean_object* v___x_318_; size_t v___x_319_; size_t v___x_320_; lean_object* v_j_321_; lean_object* v___x_322_; 
v_es_317_ = lean_ctor_get(v_x_314_, 0);
v___x_318_ = lean_box(2);
v___x_319_ = ((size_t)31ULL);
v___x_320_ = lean_usize_land(v_x_315_, v___x_319_);
v_j_321_ = lean_usize_to_nat(v___x_320_);
v___x_322_ = lean_array_get_borrowed(v___x_318_, v_es_317_, v_j_321_);
lean_dec(v_j_321_);
switch(lean_obj_tag(v___x_322_))
{
case 0:
{
lean_object* v_key_323_; lean_object* v_val_324_; uint8_t v___x_325_; 
v_key_323_ = lean_ctor_get(v___x_322_, 0);
v_val_324_ = lean_ctor_get(v___x_322_, 1);
v___x_325_ = l_Lean_instBEqFVarId_beq(v_x_316_, v_key_323_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; 
v___x_326_ = lean_box(0);
return v___x_326_;
}
else
{
lean_object* v___x_327_; 
lean_inc(v_val_324_);
v___x_327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_327_, 0, v_val_324_);
return v___x_327_;
}
}
case 1:
{
lean_object* v_node_328_; size_t v___x_329_; size_t v___x_330_; 
v_node_328_ = lean_ctor_get(v___x_322_, 0);
v___x_329_ = ((size_t)5ULL);
v___x_330_ = lean_usize_shift_right(v_x_315_, v___x_329_);
v_x_314_ = v_node_328_;
v_x_315_ = v___x_330_;
goto _start;
}
case 2:
{
lean_object* v___x_332_; 
v___x_332_ = lean_box(0);
return v___x_332_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_333_; lean_object* v_vs_334_; lean_object* v___x_335_; size_t v_i_336_; lean_object* v___x_337_; 
v_ks_333_ = lean_ctor_get(v_x_314_, 0);
v_vs_334_ = lean_ctor_get(v_x_314_, 1);
v___x_335_ = lean_box(0);
v_i_336_ = ((size_t)0ULL);
v___x_337_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg(v_ks_333_, v_vs_334_, v_x_316_, v___x_335_, v_i_336_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg___boxed(lean_object* v_x_338_, lean_object* v_x_339_, lean_object* v_x_340_){
_start:
{
size_t v_x_29968__boxed_341_; lean_object* v_res_342_; 
v_x_29968__boxed_341_ = lean_unbox_usize(v_x_339_);
lean_dec(v_x_339_);
v_res_342_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg(v_x_338_, v_x_29968__boxed_341_, v_x_340_);
lean_dec(v_x_340_);
lean_dec_ref(v_x_338_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg(lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
uint64_t v___x_345_; size_t v___x_346_; lean_object* v___x_347_; 
v___x_345_ = l_Lean_instHashableFVarId_hash(v_x_344_);
v___x_346_ = lean_uint64_to_usize(v___x_345_);
v___x_347_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg(v_x_343_, v___x_346_, v_x_344_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg___boxed(lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg(v_x_348_, v_x_349_);
lean_dec(v_x_349_);
lean_dec_ref(v_x_348_);
return v_res_350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0(lean_object* v___x_355_, lean_object* v_f_356_, lean_object* v_args_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_pinfos_369_; uint8_t v___x_385_; 
v___x_385_ = l_Lean_Meta_Grind_isMarkedSubsingletonConst(v_f_356_);
if (v___x_385_ == 0)
{
goto v___jp_377_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_386_ = lean_array_get_size(v_args_357_);
v___x_387_ = lean_unsigned_to_nat(2u);
v___x_388_ = lean_nat_dec_eq(v___x_386_, v___x_387_);
if (v___x_388_ == 0)
{
goto v___jp_377_;
}
else
{
lean_object* v___x_389_; lean_object* v___x_390_; 
lean_dec_ref(v_f_356_);
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_array_get_borrowed(v___x_355_, v_args_357_, v___x_389_);
lean_inc(v___x_390_);
return l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v___x_390_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
}
}
v___jp_368_:
{
lean_object* v___y_370_; uint8_t v___y_371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_f_356_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
lean_object* v___x_372_; lean_object* v___x_373_; uint64_t v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v___x_372_ = lean_array_get_size(v_args_357_);
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_unbox_uint64(v___y_370_);
lean_dec(v___y_370_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg(v___x_372_, v_args_357_, v_pinfos_369_, v___x_373_, v___x_374_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
lean_dec_ref(v_pinfos_369_);
struct lean_results_1 _res = {v___y_375_, v___y_376_};
return _res;
}
else
{
lean_dec_ref(v_pinfos_369_);
struct lean_results_1 _res = {v___y_370_, v___y_371_};
return _res;
}
}
v___jp_377_:
{
uint8_t v___x_378_; 
v___x_378_ = l_Lean_Expr_hasLooseBVars(v_f_356_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; lean_object* v___y_380_; uint8_t v___y_381_; 
v___x_379_ = lean_box(0);
lean_inc_ref(v_f_356_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_356_, v___x_379_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
if (v___y_381_ == 0)
{
lean_object* v_paramInfo_382_; 
v_paramInfo_382_ = lean_ctor_get(v___y_380_, 0);
lean_inc_ref(v_paramInfo_382_);
lean_dec(v___y_380_);
v_pinfos_369_ = v_paramInfo_382_;
goto v___jp_368_;
}
else
{
uint8_t v_tag_383_; 
lean_dec_ref(v_f_356_);
v_tag_383_ = 1;
struct lean_results_1 _res = {v___y_380_, v_tag_383_};
return _res;
}
}
else
{
lean_object* v___x_384_; 
v___x_384_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___closed__0));
v_pinfos_369_ = v___x_384_;
goto v___jp_368_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(lean_object* v_e_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
uint64_t v_a_405_; lean_object* v___y_406_; lean_object* v_n_437_; lean_object* v_d_438_; lean_object* v_b_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_459_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v_anchors_464_; lean_object* v___x_465_; 
v___x_462_ = l_Lean_instInhabitedExpr;
v___x_463_ = lean_st_ref_get(v_a_396_);
v_anchors_464_ = lean_ctor_get(v___x_463_, 10);
lean_inc_ref(v_anchors_464_);
lean_dec(v___x_463_);
v___x_465_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg(v_anchors_464_, v_e_393_);
lean_dec_ref(v_anchors_464_);
if (lean_obj_tag(v___x_465_) == 1)
{
lean_object* v_val_466_; uint8_t v_tag_467_; 
lean_dec_ref(v_e_393_);
v_val_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_val_466_);
lean_dec_ref_known(v___x_465_, 1);
v_tag_467_ = 0;
struct lean_results_1 _res = {v_val_466_, v_tag_467_};
return _res;
}
else
{
lean_dec(v___x_465_);
switch(lean_ptr_tag(v_e_393_))
{
case 0:
{
lean_object* v_deBruijnIndex_468_; uint64_t v___x_469_; 
v_deBruijnIndex_468_ = lean_ctor_get(v_e_393_, 0);
v___x_469_ = lean_uint64_of_nat(v_deBruijnIndex_468_);
v_a_405_ = v___x_469_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
case 1:
{
lean_object* v_fvarId_470_; lean_object* v___x_471_; lean_object* v_fvarAnchors_472_; lean_object* v___x_473_; 
v_fvarId_470_ = lean_ctor_get(v_e_393_, 0);
v___x_471_ = lean_st_ref_get(v_a_396_);
v_fvarAnchors_472_ = lean_ctor_get(v___x_471_, 11);
lean_inc_ref(v_fvarAnchors_472_);
lean_dec(v___x_471_);
v___x_473_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg(v_fvarAnchors_472_, v_fvarId_470_);
lean_dec_ref(v_fvarAnchors_472_);
if (lean_obj_tag(v___x_473_) == 1)
{
lean_object* v_val_474_; uint64_t v___x_475_; 
v_val_474_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_val_474_);
lean_dec_ref_known(v___x_473_, 1);
v___x_475_ = lean_unbox_uint64(v_val_474_);
lean_dec(v_val_474_);
v_a_405_ = v___x_475_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
lean_object* v___y_476_; uint8_t v___y_477_; 
lean_dec(v___x_473_);
lean_inc(v_fvarId_470_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_470_, v_a_399_, v_a_401_, v_a_402_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = l_Lean_LocalDecl_userName(v___y_476_);
lean_dec(v___y_476_);
v___x_479_ = l_Lean_Name_eraseMacroScopes(v___x_478_);
lean_dec(v___x_478_);
if (lean_obj_tag(v___x_479_) == 0)
{
uint64_t v___x_480_; 
v___x_480_ = 1723ULL;
v_a_405_ = v___x_480_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
uint64_t v_hash_481_; 
v_hash_481_ = lean_ctor_get_uint64(v___x_479_, sizeof(void*)*2);
lean_dec(v___x_479_);
v_a_405_ = v_hash_481_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
}
else
{
uint8_t v_tag_482_; 
lean_dec_ref_known(v_e_393_, 1);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_482_};
return _res;
}
}
}
case 4:
{
lean_object* v_declName_483_; lean_object* v___y_484_; uint8_t v___y_485_; 
v_declName_483_ = lean_ctor_get(v_e_393_, 0);
lean_inc(v_declName_483_);
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__4___redArg(v_declName_483_, v_a_402_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
uint8_t v___x_486_; 
v___x_486_ = lean_unbox(v___y_484_);
lean_dec(v___y_484_);
if (v___x_486_ == 0)
{
uint64_t v___x_487_; 
lean_inc(v_declName_483_);
v___x_487_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(v_declName_483_);
v_a_405_ = v___x_487_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
uint64_t v___x_488_; 
v___x_488_ = 0ULL;
v_a_405_ = v___x_488_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
}
else
{
uint8_t v_tag_489_; 
lean_dec_ref_known(v_e_393_, 2);
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_489_};
return _res;
}
}
case 5:
{
lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_490_ = l_Lean_Expr_getAppFn(v_e_393_);
v___x_491_ = l_Lean_Expr_isApp(v_e_393_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0(v___x_462_, v___x_490_, v___x_492_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___x_493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_493_, 0, _res.v0);
}
v___y_459_ = v___x_493_;
goto v___jp_458_;
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_494_ = l_Lean_Expr_getAppNumArgs(v_e_393_);
v___x_495_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_494_, v_e_393_);
lean_dec(v___x_494_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0(v___x_462_, v___x_490_, v___x_495_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___x_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_496_, 0, _res.v0);
}
lean_dec_ref(v___x_495_);
v___y_459_ = v___x_496_;
goto v___jp_458_;
}
}
case 6:
{
lean_object* v_binderName_497_; lean_object* v_binderType_498_; lean_object* v_body_499_; 
v_binderName_497_ = lean_ctor_get(v_e_393_, 0);
v_binderType_498_ = lean_ctor_get(v_e_393_, 1);
v_body_499_ = lean_ctor_get(v_e_393_, 2);
lean_inc_ref(v_body_499_);
lean_inc_ref(v_binderType_498_);
lean_inc(v_binderName_497_);
v_n_437_ = v_binderName_497_;
v_d_438_ = v_binderType_498_;
v_b_439_ = v_body_499_;
v___y_440_ = v_a_394_;
v___y_441_ = v_a_395_;
v___y_442_ = v_a_396_;
v___y_443_ = v_a_397_;
v___y_444_ = v_a_398_;
v___y_445_ = v_a_399_;
v___y_446_ = v_a_400_;
v___y_447_ = v_a_401_;
v___y_448_ = v_a_402_;
goto v___jp_436_;
}
case 7:
{
lean_object* v_binderName_500_; lean_object* v_binderType_501_; lean_object* v_body_502_; 
v_binderName_500_ = lean_ctor_get(v_e_393_, 0);
v_binderType_501_ = lean_ctor_get(v_e_393_, 1);
v_body_502_ = lean_ctor_get(v_e_393_, 2);
lean_inc_ref(v_body_502_);
lean_inc_ref(v_binderType_501_);
lean_inc(v_binderName_500_);
v_n_437_ = v_binderName_500_;
v_d_438_ = v_binderType_501_;
v_b_439_ = v_body_502_;
v___y_440_ = v_a_394_;
v___y_441_ = v_a_395_;
v___y_442_ = v_a_396_;
v___y_443_ = v_a_397_;
v___y_444_ = v_a_398_;
v___y_445_ = v_a_399_;
v___y_446_ = v_a_400_;
v___y_447_ = v_a_401_;
v___y_448_ = v_a_402_;
goto v___jp_436_;
}
case 8:
{
lean_object* v_declName_503_; lean_object* v_type_504_; lean_object* v_value_505_; lean_object* v_body_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
v_declName_503_ = lean_ctor_get(v_e_393_, 0);
v_type_504_ = lean_ctor_get(v_e_393_, 1);
v_value_505_ = lean_ctor_get(v_e_393_, 2);
v_body_506_ = lean_ctor_get(v_e_393_, 3);
lean_inc_ref(v_value_505_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_value_505_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
lean_object* v___y_509_; uint8_t v___y_510_; 
lean_inc_ref(v_type_504_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_type_504_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
if (v___y_510_ == 0)
{
lean_object* v___y_511_; uint8_t v___y_512_; 
lean_inc_ref(v_body_506_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_body_506_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
uint64_t v___x_513_; uint64_t v___x_514_; uint64_t v___x_515_; uint64_t v___x_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v___x_519_; 
lean_inc(v_declName_503_);
v___x_513_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(v_declName_503_);
v___x_514_ = lean_unbox_uint64(v___y_509_);
lean_dec(v___y_509_);
v___x_515_ = lean_unbox_uint64(v___y_511_);
lean_dec(v___y_511_);
v___x_516_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_514_, v___x_515_);
v___x_517_ = lean_unbox_uint64(v___y_507_);
lean_dec(v___y_507_);
v___x_518_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_517_, v___x_516_);
v___x_519_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_513_, v___x_518_);
v_a_405_ = v___x_519_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
lean_dec(v___y_509_);
lean_dec(v___y_507_);
lean_dec_ref_known(v_e_393_, 4);
struct lean_results_1 _res = {v___y_511_, v___y_512_};
return _res;
}
}
else
{
lean_dec(v___y_507_);
lean_dec_ref_known(v_e_393_, 4);
struct lean_results_1 _res = {v___y_509_, v___y_510_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_393_, 4);
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
}
case 9:
{
lean_object* v_a_520_; uint64_t v___x_521_; 
v_a_520_ = lean_ctor_get(v_e_393_, 0);
v___x_521_ = l_Lean_Literal_hash(v_a_520_);
v_a_405_ = v___x_521_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
case 10:
{
lean_object* v_expr_522_; lean_object* v___y_523_; uint8_t v___y_524_; 
v_expr_522_ = lean_ctor_get(v_e_393_, 1);
lean_inc_ref(v_expr_522_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_expr_522_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
if (v___y_524_ == 0)
{
uint64_t v___x_525_; 
v___x_525_ = lean_unbox_uint64(v___y_523_);
lean_dec(v___y_523_);
v_a_405_ = v___x_525_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
lean_dec_ref_known(v_e_393_, 2);
struct lean_results_1 _res = {v___y_523_, v___y_524_};
return _res;
}
}
case 11:
{
lean_object* v_idx_526_; lean_object* v_struct_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
v_idx_526_ = lean_ctor_get(v_e_393_, 1);
v_struct_527_ = lean_ctor_get(v_e_393_, 2);
lean_inc_ref(v_struct_527_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_struct_527_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
uint64_t v___x_530_; uint64_t v___x_531_; uint64_t v___x_532_; 
v___x_530_ = lean_uint64_of_nat(v_idx_526_);
v___x_531_ = lean_unbox_uint64(v___y_528_);
lean_dec(v___y_528_);
v___x_532_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_530_, v___x_531_);
v_a_405_ = v___x_532_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
lean_dec_ref_known(v_e_393_, 3);
struct lean_results_1 _res = {v___y_528_, v___y_529_};
return _res;
}
}
default: 
{
uint64_t v___x_533_; 
v___x_533_ = 0ULL;
v_a_405_ = v___x_533_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
}
}
v___jp_404_:
{
lean_object* v___x_407_; lean_object* v_congrThms_408_; lean_object* v_simp_409_; lean_object* v_symSimp_410_; lean_object* v_symDSimp_411_; lean_object* v_lastTag_412_; lean_object* v_counters_413_; lean_object* v_splitDiags_414_; lean_object* v_ematchDiags_415_; lean_object* v_lawfulEqCmpMap_416_; lean_object* v_reflCmpMap_417_; lean_object* v_anchors_418_; lean_object* v_fvarAnchors_419_; lean_object* v_instanceMap_420_; lean_object* v_hoistedDecls_421_; lean_object* v_proofInfos_422_; lean_object* v_numBranches_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_435_; 
v___x_407_ = lean_st_ref_take(v___y_406_);
v_congrThms_408_ = lean_ctor_get(v___x_407_, 0);
v_simp_409_ = lean_ctor_get(v___x_407_, 1);
v_symSimp_410_ = lean_ctor_get(v___x_407_, 2);
v_symDSimp_411_ = lean_ctor_get(v___x_407_, 3);
v_lastTag_412_ = lean_ctor_get(v___x_407_, 4);
v_counters_413_ = lean_ctor_get(v___x_407_, 5);
v_splitDiags_414_ = lean_ctor_get(v___x_407_, 6);
v_ematchDiags_415_ = lean_ctor_get(v___x_407_, 7);
v_lawfulEqCmpMap_416_ = lean_ctor_get(v___x_407_, 8);
v_reflCmpMap_417_ = lean_ctor_get(v___x_407_, 9);
v_anchors_418_ = lean_ctor_get(v___x_407_, 10);
v_fvarAnchors_419_ = lean_ctor_get(v___x_407_, 11);
v_instanceMap_420_ = lean_ctor_get(v___x_407_, 12);
v_hoistedDecls_421_ = lean_ctor_get(v___x_407_, 13);
v_proofInfos_422_ = lean_ctor_get(v___x_407_, 14);
v_numBranches_423_ = lean_ctor_get(v___x_407_, 15);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_435_ == 0)
{
v___x_425_ = v___x_407_;
v_isShared_426_ = v_isSharedCheck_435_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_numBranches_423_);
lean_inc(v_proofInfos_422_);
lean_inc(v_hoistedDecls_421_);
lean_inc(v_instanceMap_420_);
lean_inc(v_fvarAnchors_419_);
lean_inc(v_anchors_418_);
lean_inc(v_reflCmpMap_417_);
lean_inc(v_lawfulEqCmpMap_416_);
lean_inc(v_ematchDiags_415_);
lean_inc(v_splitDiags_414_);
lean_inc(v_counters_413_);
lean_inc(v_lastTag_412_);
lean_inc(v_symDSimp_411_);
lean_inc(v_symSimp_410_);
lean_inc(v_simp_409_);
lean_inc(v_congrThms_408_);
lean_dec(v___x_407_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_435_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_427_ = lean_box_uint64(v_a_405_);
v___x_428_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0___redArg(v_anchors_418_, v_e_393_, v___x_427_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 10, v___x_428_);
v___x_430_ = v___x_425_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v_congrThms_408_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_simp_409_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_symSimp_410_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v_symDSimp_411_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v_lastTag_412_);
lean_ctor_set(v_reuseFailAlloc_434_, 5, v_counters_413_);
lean_ctor_set(v_reuseFailAlloc_434_, 6, v_splitDiags_414_);
lean_ctor_set(v_reuseFailAlloc_434_, 7, v_ematchDiags_415_);
lean_ctor_set(v_reuseFailAlloc_434_, 8, v_lawfulEqCmpMap_416_);
lean_ctor_set(v_reuseFailAlloc_434_, 9, v_reflCmpMap_417_);
lean_ctor_set(v_reuseFailAlloc_434_, 10, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_434_, 11, v_fvarAnchors_419_);
lean_ctor_set(v_reuseFailAlloc_434_, 12, v_instanceMap_420_);
lean_ctor_set(v_reuseFailAlloc_434_, 13, v_hoistedDecls_421_);
lean_ctor_set(v_reuseFailAlloc_434_, 14, v_proofInfos_422_);
lean_ctor_set(v_reuseFailAlloc_434_, 15, v_numBranches_423_);
v___x_430_ = v_reuseFailAlloc_434_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
lean_object* v___x_431_; uint8_t v_tag_432_; lean_object* v___x_433_; 
v___x_431_ = lean_st_ref_put(v___y_406_, v___x_430_);
v_tag_432_ = 0;
v___x_433_ = lean_box_uint64(v_a_405_);
struct lean_results_1 _res = {v___x_433_, v_tag_432_};
return _res;
}
}
}
v___jp_436_:
{
lean_object* v___y_449_; uint8_t v___y_450_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_d_438_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
if (v___y_450_ == 0)
{
lean_object* v___y_451_; uint8_t v___y_452_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_b_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
uint64_t v___x_453_; uint64_t v___x_454_; uint64_t v___x_455_; uint64_t v___x_456_; uint64_t v___x_457_; 
v___x_453_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_hashName(v_n_437_);
v___x_454_ = lean_unbox_uint64(v___y_449_);
lean_dec(v___y_449_);
v___x_455_ = lean_unbox_uint64(v___y_451_);
lean_dec(v___y_451_);
v___x_456_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_454_, v___x_455_);
v___x_457_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v___x_453_, v___x_456_);
v_a_405_ = v___x_457_;
v___y_406_ = v___y_442_;
goto v___jp_404_;
}
else
{
lean_dec(v___y_449_);
lean_dec(v_n_437_);
lean_dec_ref(v_e_393_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
else
{
lean_dec_ref(v_b_439_);
lean_dec(v_n_437_);
lean_dec_ref(v_e_393_);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
v___jp_458_:
{
if (lean_ptr_tag(v___y_459_) == 0)
{
lean_object* v_a_460_; uint64_t v___x_461_; 
v_a_460_ = lean_ctor_get(v___y_459_, 0);
lean_inc(v_a_460_);
lean_dec_ref_known(v___y_459_, 1);
v___x_461_ = lean_unbox_uint64(v_a_460_);
lean_dec(v_a_460_);
v_a_405_ = v___x_461_;
v___y_406_ = v_a_396_;
goto v___jp_404_;
}
else
{
lean_dec_ref(v_e_393_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_459_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_459_);
lean_dec_ref(v___y_459_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg(lean_object* v_upperBound_534_, lean_object* v_args_535_, lean_object* v_pinfos_536_, lean_object* v_a_537_, uint64_t v_b_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
uint64_t v_a_550_; uint8_t v___x_555_; 
v___x_555_ = lean_nat_dec_lt(v_a_537_, v_upperBound_534_);
if (v___x_555_ == 0)
{
uint8_t v_tag_556_; lean_object* v___x_557_; 
lean_dec(v_a_537_);
v_tag_556_ = 0;
v___x_557_ = lean_box_uint64(v_b_538_);
struct lean_results_1 _res = {v___x_557_, v_tag_556_};
return _res;
}
else
{
lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v___x_558_ = lean_array_fget_borrowed(v_args_535_, v_a_537_);
v___x_559_ = lean_array_get_size(v_pinfos_536_);
v___x_560_ = lean_nat_dec_lt(v_a_537_, v___x_559_);
if (v___x_560_ == 0)
{
lean_object* v___y_561_; uint8_t v___y_562_; 
lean_inc(v___x_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v___x_558_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
uint64_t v___x_563_; uint64_t v___x_564_; 
v___x_563_ = lean_unbox_uint64(v___y_561_);
lean_dec(v___y_561_);
v___x_564_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v_b_538_, v___x_563_);
v_a_550_ = v___x_564_;
goto v___jp_549_;
}
else
{
lean_dec(v_a_537_);
struct lean_results_1 _res = {v___y_561_, v___y_562_};
return _res;
}
}
else
{
lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_565_ = lean_array_fget_borrowed(v_pinfos_536_, v_a_537_);
v___x_566_ = l_Lean_Meta_ParamInfo_isImplicit(v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; 
lean_inc(v___x_558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v___x_558_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
uint64_t v___x_569_; uint64_t v___x_570_; 
v___x_569_ = lean_unbox_uint64(v___y_567_);
lean_dec(v___y_567_);
v___x_570_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_mix(v_b_538_, v___x_569_);
v_a_550_ = v___x_570_;
goto v___jp_549_;
}
else
{
lean_dec(v_a_537_);
struct lean_results_1 _res = {v___y_567_, v___y_568_};
return _res;
}
}
else
{
v_a_550_ = v_b_538_;
goto v___jp_549_;
}
}
}
v___jp_549_:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_unsigned_to_nat(1u);
v___x_552_ = lean_nat_add(v_a_537_, v___x_551_);
lean_dec(v_a_537_);
v_a_537_ = v___x_552_;
v_b_538_ = v_a_550_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg___boxed(lean_object* v_upperBound_571_, lean_object* v_args_572_, lean_object* v_pinfos_573_, lean_object* v_a_574_, lean_object* v_b_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_){
_start:
{
uint64_t v_b_boxed_586_; lean_object* v_res_587_; 
v_b_boxed_586_ = lean_unbox_uint64(v_b_575_);
lean_dec_ref(v_b_575_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg(v_upperBound_571_, v_args_572_, v_pinfos_573_, v_a_574_, v_b_boxed_586_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v_pinfos_573_);
lean_dec_ref(v_args_572_);
lean_dec(v_upperBound_571_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0___boxed(lean_object* v___x_588_, lean_object* v_f_589_, lean_object* v_args_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___lam__0(v___x_588_, v_f_589_, v_args_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec(v___y_591_);
lean_dec_ref(v_args_590_);
lean_dec_ref(v___x_588_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore___boxed(lean_object* v_e_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_e_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0(lean_object* v_00_u03b2_614_, lean_object* v_x_615_, lean_object* v_x_616_, lean_object* v_x_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0___redArg(v_x_615_, v_x_616_, v_x_617_);
return v___x_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1(lean_object* v_upperBound_619_, lean_object* v_args_620_, lean_object* v_pinfos_621_, lean_object* v_inst_622_, lean_object* v_R_623_, lean_object* v_a_624_, uint64_t v_b_625_, lean_object* v_c_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___redArg(v_upperBound_619_, v_args_620_, v_pinfos_621_, v_a_624_, v_b_625_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_639_ = _args[0];
lean_object* v_args_640_ = _args[1];
lean_object* v_pinfos_641_ = _args[2];
lean_object* v_inst_642_ = _args[3];
lean_object* v_R_643_ = _args[4];
lean_object* v_a_644_ = _args[5];
lean_object* v_b_645_ = _args[6];
lean_object* v_c_646_ = _args[7];
lean_object* v___y_647_ = _args[8];
lean_object* v___y_648_ = _args[9];
lean_object* v___y_649_ = _args[10];
lean_object* v___y_650_ = _args[11];
lean_object* v___y_651_ = _args[12];
lean_object* v___y_652_ = _args[13];
lean_object* v___y_653_ = _args[14];
lean_object* v___y_654_ = _args[15];
lean_object* v___y_655_ = _args[16];
lean_object* v___y_656_ = _args[17];
_start:
{
uint64_t v_b_boxed_657_; lean_object* v_res_658_; 
v_b_boxed_657_ = lean_unbox_uint64(v_b_645_);
lean_dec_ref(v_b_645_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__1(v_upperBound_639_, v_args_640_, v_pinfos_641_, v_inst_642_, v_R_643_, v_a_644_, v_b_boxed_657_, v_c_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v_pinfos_641_);
lean_dec_ref(v_args_640_);
lean_dec(v_upperBound_639_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2(lean_object* v_00_u03b2_659_, lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___redArg(v_x_660_, v_x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2___boxed(lean_object* v_00_u03b2_663_, lean_object* v_x_664_, lean_object* v_x_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2(v_00_u03b2_663_, v_x_664_, v_x_665_);
lean_dec_ref(v_x_665_);
lean_dec_ref(v_x_664_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3(lean_object* v_00_u03b2_667_, lean_object* v_x_668_, lean_object* v_x_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___redArg(v_x_668_, v_x_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3___boxed(lean_object* v_00_u03b2_671_, lean_object* v_x_672_, lean_object* v_x_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3(v_00_u03b2_671_, v_x_672_, v_x_673_);
lean_dec(v_x_673_);
lean_dec_ref(v_x_672_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0(lean_object* v_00_u03b2_675_, lean_object* v_x_676_, size_t v_x_677_, size_t v_x_678_, lean_object* v_x_679_, lean_object* v_x_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___redArg(v_x_676_, v_x_677_, v_x_678_, v_x_679_, v_x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0___boxed(lean_object* v_00_u03b2_682_, lean_object* v_x_683_, lean_object* v_x_684_, lean_object* v_x_685_, lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
size_t v_x_30525__boxed_688_; size_t v_x_30526__boxed_689_; lean_object* v_res_690_; 
v_x_30525__boxed_688_ = lean_unbox_usize(v_x_684_);
lean_dec(v_x_684_);
v_x_30526__boxed_689_ = lean_unbox_usize(v_x_685_);
lean_dec(v_x_685_);
v_res_690_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0(v_00_u03b2_682_, v_x_683_, v_x_30525__boxed_688_, v_x_30526__boxed_689_, v_x_686_, v_x_687_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3(lean_object* v_00_u03b2_691_, lean_object* v_x_692_, size_t v_x_693_, lean_object* v_x_694_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___redArg(v_x_692_, v_x_693_, v_x_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3___boxed(lean_object* v_00_u03b2_696_, lean_object* v_x_697_, lean_object* v_x_698_, lean_object* v_x_699_){
_start:
{
size_t v_x_30542__boxed_700_; lean_object* v_res_701_; 
v_x_30542__boxed_700_ = lean_unbox_usize(v_x_698_);
lean_dec(v_x_698_);
v_res_701_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3(v_00_u03b2_696_, v_x_697_, v_x_30542__boxed_700_, v_x_699_);
lean_dec_ref(v_x_699_);
lean_dec_ref(v_x_697_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5(lean_object* v_00_u03b2_702_, lean_object* v_x_703_, size_t v_x_704_, lean_object* v_x_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___redArg(v_x_703_, v_x_704_, v_x_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5___boxed(lean_object* v_00_u03b2_707_, lean_object* v_x_708_, lean_object* v_x_709_, lean_object* v_x_710_){
_start:
{
size_t v_x_30553__boxed_711_; lean_object* v_res_712_; 
v_x_30553__boxed_711_ = lean_unbox_usize(v_x_709_);
lean_dec(v_x_709_);
v_res_712_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5(v_00_u03b2_707_, v_x_708_, v_x_30553__boxed_711_, v_x_710_);
lean_dec(v_x_710_);
lean_dec_ref(v_x_708_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_713_, lean_object* v_n_714_, lean_object* v_k_715_, lean_object* v_v_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2___redArg(v_n_714_, v_k_715_, v_v_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_718_, size_t v_depth_719_, lean_object* v_keys_720_, lean_object* v_vals_721_, lean_object* v_heq_722_, lean_object* v_i_723_, lean_object* v_entries_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___redArg(v_depth_719_, v_keys_720_, v_vals_721_, v_i_723_, v_entries_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_726_, lean_object* v_depth_727_, lean_object* v_keys_728_, lean_object* v_vals_729_, lean_object* v_heq_730_, lean_object* v_i_731_, lean_object* v_entries_732_){
_start:
{
size_t v_depth_boxed_733_; lean_object* v_res_734_; 
v_depth_boxed_733_ = lean_unbox_usize(v_depth_727_);
lean_dec(v_depth_727_);
v_res_734_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__3(v_00_u03b2_726_, v_depth_boxed_733_, v_keys_728_, v_vals_729_, v_heq_730_, v_i_731_, v_entries_732_);
lean_dec_ref(v_vals_729_);
lean_dec_ref(v_keys_728_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7(lean_object* v_00_u03b2_735_, lean_object* v_keys_736_, lean_object* v_vals_737_, lean_object* v_heq_738_, lean_object* v_k_739_, lean_object* v_miss_740_, size_t v_i_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___redArg(v_keys_736_, v_vals_737_, v_k_739_, v_miss_740_, v_i_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7___boxed(lean_object* v_00_u03b2_743_, lean_object* v_keys_744_, lean_object* v_vals_745_, lean_object* v_heq_746_, lean_object* v_k_747_, lean_object* v_miss_748_, lean_object* v_i_749_){
_start:
{
size_t v_i_boxed_750_; lean_object* v_res_751_; 
v_i_boxed_750_ = lean_unbox_usize(v_i_749_);
lean_dec(v_i_749_);
v_res_751_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__2_spec__3_spec__7(v_00_u03b2_743_, v_keys_744_, v_vals_745_, v_heq_746_, v_k_747_, v_miss_748_, v_i_boxed_750_);
lean_dec(v_miss_748_);
lean_dec_ref(v_k_747_);
lean_dec_ref(v_vals_745_);
lean_dec_ref(v_keys_744_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10(lean_object* v_00_u03b2_752_, lean_object* v_keys_753_, lean_object* v_vals_754_, lean_object* v_heq_755_, lean_object* v_k_756_, lean_object* v_miss_757_, size_t v_i_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___redArg(v_keys_753_, v_vals_754_, v_k_756_, v_miss_757_, v_i_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10___boxed(lean_object* v_00_u03b2_760_, lean_object* v_keys_761_, lean_object* v_vals_762_, lean_object* v_heq_763_, lean_object* v_k_764_, lean_object* v_miss_765_, lean_object* v_i_766_){
_start:
{
size_t v_i_boxed_767_; lean_object* v_res_768_; 
v_i_boxed_767_ = lean_unbox_usize(v_i_766_);
lean_dec(v_i_766_);
v_res_768_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__3_spec__5_spec__10(v_00_u03b2_760_, v_keys_761_, v_vals_762_, v_heq_763_, v_k_764_, v_miss_765_, v_i_boxed_767_);
lean_dec(v_miss_765_);
lean_dec(v_k_764_);
lean_dec_ref(v_vals_762_);
lean_dec_ref(v_keys_761_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_769_, lean_object* v_x_770_, lean_object* v_x_771_, lean_object* v_x_772_, lean_object* v_x_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore_spec__0_spec__0_spec__2_spec__6___redArg(v_x_770_, v_x_771_, v_x_772_, v_x_773_);
return v___x_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAnchor(lean_object* v_e_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
lean_object* v___y_788_; uint8_t v___y_789_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_anchorsEnabled___redArg(v_a_779_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
uint8_t v___x_790_; 
v___x_790_ = lean_unbox(v___y_788_);
lean_dec(v___y_788_);
if (v___x_790_ == 0)
{
uint8_t v_tag_791_; lean_object* v___x_792_; 
lean_dec_ref(v_e_777_);
v_tag_791_ = 0;
v___x_792_ = ((lean_object*)(l_Lean_Meta_Grind_getAnchor___boxed__const__1));
struct lean_results_1 _res = {v___x_792_, v_tag_791_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getAnchorCore(v_e_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
}
}
else
{
uint8_t v_tag_795_; 
lean_dec_ref(v_e_777_);
v_tag_795_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAnchor___boxed(lean_object* v_e_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAnchor(v_e_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
lean_dec(v_a_801_);
lean_dec_ref(v_a_800_);
lean_dec(v_a_799_);
lean_dec_ref(v_a_798_);
lean_dec(v_a_797_);
return v_res_807_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_AnchorRef_matches(lean_object* v_anchorRef_808_, uint64_t v_anchor_809_){
_start:
{
lean_object* v_numDigits_810_; uint64_t v_anchorPrefix_811_; uint64_t v___x_812_; uint64_t v___x_813_; uint64_t v___x_814_; uint64_t v___x_815_; uint64_t v_shift_816_; uint64_t v___x_817_; uint8_t v___x_818_; 
v_numDigits_810_ = lean_ctor_get(v_anchorRef_808_, 0);
v_anchorPrefix_811_ = lean_ctor_get_uint64(v_anchorRef_808_, sizeof(void*)*1);
v___x_812_ = 64ULL;
v___x_813_ = lean_uint64_of_nat(v_numDigits_810_);
v___x_814_ = 2ULL;
v___x_815_ = lean_uint64_shift_left(v___x_813_, v___x_814_);
v_shift_816_ = lean_uint64_sub(v___x_812_, v___x_815_);
v___x_817_ = lean_uint64_shift_right(v_anchor_809_, v_shift_816_);
v___x_818_ = lean_uint64_dec_eq(v_anchorPrefix_811_, v___x_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AnchorRef_matches___boxed(lean_object* v_anchorRef_819_, lean_object* v_anchor_820_){
_start:
{
uint64_t v_anchor_boxed_821_; uint8_t v_res_822_; lean_object* v_r_823_; 
v_anchor_boxed_821_ = lean_unbox_uint64(v_anchor_820_);
lean_dec_ref(v_anchor_820_);
v_res_822_ = l_Lean_Meta_Grind_AnchorRef_matches(v_anchorRef_819_, v_anchor_boxed_821_);
lean_dec_ref(v_anchorRef_819_);
v_r_823_ = lean_box(v_res_822_);
return v_r_823_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10(void){
_start:
{
lean_object* v___x_843_; lean_object* v___f_844_; 
v___x_843_ = lean_alloc_closure((void*)(l_instDecidableEqUInt64___boxed), 2, 0);
v___f_844_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_844_, 0, v___x_843_);
return v___f_844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0___boxed(lean_object* v_inst_846_, lean_object* v_shift_847_, lean_object* v___f_848_, lean_object* v___f_849_, lean_object* v_numDigits_850_, lean_object* v_es_851_, lean_object* v___x_852_, lean_object* v_a_853_, lean_object* v_x_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0(v_inst_846_, v_shift_847_, v___f_848_, v___f_849_, v_numDigits_850_, v_es_851_, v___x_852_, v_a_853_, v_x_854_, v___y_855_);
lean_dec(v_numDigits_850_);
lean_dec(v_shift_847_);
return v_res_856_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_857_ = lean_box(0);
v___x_858_ = lean_unsigned_to_nat(16u);
v___x_859_ = lean_mk_array(v___x_858_, v___x_857_);
return v___x_859_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13(void){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v_found_862_; 
v___x_860_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__12);
v___x_861_ = lean_unsigned_to_nat(0u);
v_found_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_found_862_, 0, v___x_861_);
lean_ctor_set(v_found_862_, 1, v___x_860_);
return v_found_862_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14(void){
_start:
{
lean_object* v_found_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v_found_863_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__13);
v___x_864_ = lean_box(0);
v___x_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v_found_863_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg(lean_object* v_inst_866_, lean_object* v_es_867_, lean_object* v_numDigits_868_){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_869_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__9));
v___x_870_ = lean_unsigned_to_nat(4u);
v___x_871_ = lean_nat_mul(v___x_870_, v_numDigits_868_);
v___x_872_ = lean_unsigned_to_nat(64u);
v___x_873_ = lean_nat_dec_lt(v___x_871_, v___x_872_);
if (v___x_873_ == 0)
{
lean_dec(v___x_871_);
lean_dec_ref(v_es_867_);
lean_dec_ref(v_inst_866_);
return v_numDigits_868_;
}
else
{
lean_object* v___f_874_; lean_object* v___f_875_; lean_object* v_shift_876_; lean_object* v___x_877_; lean_object* v___f_878_; lean_object* v___x_879_; size_t v_sz_880_; size_t v___x_881_; lean_object* v___x_882_; lean_object* v_fst_883_; 
v___f_874_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__10);
v___f_875_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__11));
v_shift_876_ = lean_nat_sub(v___x_872_, v___x_871_);
lean_dec(v___x_871_);
v___x_877_ = lean_box(0);
lean_inc_ref(v_es_867_);
lean_inc(v_numDigits_868_);
v___f_878_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0___boxed), 10, 7);
lean_closure_set(v___f_878_, 0, v_inst_866_);
lean_closure_set(v___f_878_, 1, v_shift_876_);
lean_closure_set(v___f_878_, 2, v___f_874_);
lean_closure_set(v___f_878_, 3, v___f_875_);
lean_closure_set(v___f_878_, 4, v_numDigits_868_);
lean_closure_set(v___f_878_, 5, v_es_867_);
lean_closure_set(v___f_878_, 6, v___x_877_);
v___x_879_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___closed__14);
v_sz_880_ = lean_array_size(v_es_867_);
v___x_881_ = ((size_t)0ULL);
v___x_882_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_869_, v_es_867_, v___f_878_, v_sz_880_, v___x_881_, v___x_879_);
v_fst_883_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_fst_883_);
lean_dec(v___x_882_);
if (!lean_is_scalar(v_fst_883_))
{
lean_object* v_val_884_; 
lean_dec(v_numDigits_868_);
v_val_884_ = lean_ctor_get(v_fst_883_, 0);
lean_inc(v_val_884_);
lean_dec_ref_known(v_fst_883_, 1);
return v_val_884_;
}
else
{
return v_numDigits_868_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg___lam__0(lean_object* v_inst_885_, lean_object* v_shift_886_, lean_object* v___f_887_, lean_object* v___f_888_, lean_object* v_numDigits_889_, lean_object* v_es_890_, lean_object* v___x_891_, lean_object* v_a_892_, lean_object* v_x_893_, lean_object* v___y_894_){
_start:
{
lean_object* v_snd_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_933_; 
v_snd_895_ = lean_ctor_get(v___y_894_, 1);
v_isSharedCheck_933_ = !lean_is_exclusive(v___y_894_);
if (v_isSharedCheck_933_ == 0)
{
lean_object* v_unused_934_; 
v_unused_934_ = lean_ctor_get(v___y_894_, 0);
lean_dec(v_unused_934_);
v___x_897_ = v___y_894_;
v_isShared_898_ = v_isSharedCheck_933_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_snd_895_);
lean_dec(v___y_894_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_933_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_899_; uint64_t v___x_900_; uint64_t v___x_901_; uint64_t v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
lean_inc_ref(v_inst_885_);
v___x_899_ = lean_apply_1(v_inst_885_, v_a_892_);
v___x_900_ = lean_uint64_of_nat(v_shift_886_);
v___x_901_ = lean_unbox_uint64(v___x_899_);
v___x_902_ = lean_uint64_shift_right(v___x_901_, v___x_900_);
v___x_903_ = lean_box_uint64(v___x_902_);
lean_inc_ref(v___f_888_);
lean_inc_ref(v___f_887_);
v___x_904_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_887_, v___f_888_, v_snd_895_, v___x_903_);
if (lean_obj_tag(v___x_904_) == 1)
{
lean_object* v_val_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_926_; 
lean_dec_ref(v___f_888_);
lean_dec_ref(v___f_887_);
v_val_905_ = lean_ctor_get(v___x_904_, 0);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_904_);
if (v_isSharedCheck_926_ == 0)
{
v___x_907_ = v___x_904_;
v_isShared_908_ = v_isSharedCheck_926_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_val_905_);
lean_dec(v___x_904_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_926_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
uint64_t v___x_909_; uint64_t v___x_910_; uint8_t v___x_911_; 
v___x_909_ = lean_unbox_uint64(v_val_905_);
lean_dec(v_val_905_);
v___x_910_ = lean_unbox_uint64(v___x_899_);
lean_dec_ref(v___x_899_);
v___x_911_ = lean_uint64_dec_eq(v___x_909_, v___x_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
lean_dec(v___x_891_);
v___x_912_ = lean_unsigned_to_nat(1u);
v___x_913_ = lean_nat_add(v_numDigits_889_, v___x_912_);
v___x_914_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg(v_inst_885_, v_es_890_, v___x_913_);
if (v_isShared_908_ == 0)
{
lean_ctor_set(v___x_907_, 0, v___x_914_);
v___x_916_ = v___x_907_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_914_);
v___x_916_ = v_reuseFailAlloc_921_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_918_; 
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 0, v___x_916_);
v___x_918_ = v___x_897_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_snd_895_);
v___x_918_ = v_reuseFailAlloc_920_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_919_; 
v___x_919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
return v___x_919_;
}
}
}
else
{
lean_object* v___x_923_; 
lean_del_object(v___x_907_);
lean_dec_ref(v_es_890_);
lean_dec_ref(v_inst_885_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 0, v___x_891_);
v___x_923_ = v___x_897_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_snd_895_);
v___x_923_ = v_reuseFailAlloc_925_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
lean_object* v___x_924_; 
v___x_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_924_, 0, v___x_923_);
return v___x_924_;
}
}
}
}
else
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
lean_dec(v___x_904_);
lean_dec_ref(v_es_890_);
lean_dec_ref(v_inst_885_);
v___x_927_ = lean_box_uint64(v___x_902_);
v___x_928_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_887_, v___f_888_, v_snd_895_, v___x_927_, v___x_899_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 1, v___x_928_);
lean_ctor_set(v___x_897_, 0, v___x_891_);
v___x_930_ = v___x_897_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v___x_928_);
v___x_930_ = v_reuseFailAlloc_932_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_931_; 
v___x_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
return v___x_931_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go(lean_object* v_00_u03b1_935_, lean_object* v_inst_936_, lean_object* v_es_937_, lean_object* v_numDigits_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg(v_inst_936_, v_es_937_, v_numDigits_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___redArg(lean_object* v_inst_940_, lean_object* v_es_941_){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = lean_unsigned_to_nat(4u);
v___x_943_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___redArg(v_inst_940_, v_es_941_, v___x_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors(lean_object* v_00_u03b1_944_, lean_object* v_inst_945_, lean_object* v_es_946_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l_Lean_Meta_Grind_getNumDigitsForAnchors___redArg(v_inst_945_, v_es_946_);
return v___x_947_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0(lean_object* v_e_948_){
_start:
{
uint64_t v_anchor_949_; 
v_anchor_949_ = lean_ctor_get_uint64(v_e_948_, sizeof(void*)*1);
return v_anchor_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0___boxed(lean_object* v_e_950_){
_start:
{
uint64_t v_res_951_; lean_object* v_r_952_; 
v_res_951_ = l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0(v_e_950_);
lean_dec_ref(v_e_950_);
v_r_952_ = lean_box_uint64(v_res_951_);
return v_r_952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg(lean_object* v_numDigits_968_, uint64_t v_anchorPrefix_969_, lean_object* v_a_970_){
_start:
{
lean_object* v_ref_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; uint8_t v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v_tag_987_; 
v_ref_972_ = lean_ctor_get(v_a_970_, 2);
v___x_973_ = ((lean_object*)(l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__1));
v___x_974_ = l_Lean_Meta_Grind_anchorPrefixToString(v_numDigits_968_, v_anchorPrefix_969_);
v___x_975_ = l_Lean_mkAtom(v___x_974_);
v___x_976_ = lean_unsigned_to_nat(1u);
v___x_977_ = lean_mk_empty_array_with_capacity(v___x_976_);
v___x_978_ = lean_array_push(v___x_977_, v___x_975_);
v___x_979_ = lean_box(2);
v___x_980_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v___x_973_);
lean_ctor_set(v___x_980_, 2, v___x_978_);
v___x_981_ = 0;
v___x_982_ = l_Lean_SourceInfo_fromRef(v_ref_972_, v___x_981_);
v___x_983_ = ((lean_object*)(l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__6));
v___x_984_ = ((lean_object*)(l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___closed__7));
lean_inc(v___x_982_);
v___x_985_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_985_, 0, v___x_982_);
lean_ctor_set(v___x_985_, 1, v___x_984_);
v___x_986_ = l_Lean_Syntax_node2(v___x_982_, v___x_983_, v___x_985_, v___x_980_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v___x_986_, v_tag_987_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg___boxed(lean_object* v_numDigits_988_, lean_object* v_anchorPrefix_989_, lean_object* v_a_990_, lean_object* v_a_991_){
_start:
{
uint64_t v_anchorPrefix_boxed_992_; lean_object* v_res_993_; 
v_anchorPrefix_boxed_992_ = lean_unbox_uint64(v_anchorPrefix_989_);
lean_dec_ref(v_anchorPrefix_989_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg(v_numDigits_988_, v_anchorPrefix_boxed_992_, v_a_990_);
v_res_993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_993_, 0, _res.v0);
}
lean_dec_ref(v_a_990_);
lean_dec(v_numDigits_988_);
return v_res_993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix(lean_object* v_numDigits_994_, uint64_t v_anchorPrefix_995_, lean_object* v_a_996_, lean_object* v_a_997_){
_start:
{
return l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg(v_numDigits_994_, v_anchorPrefix_995_, v_a_996_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___boxed(lean_object* v_numDigits_1001_, lean_object* v_anchorPrefix_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
uint64_t v_anchorPrefix_boxed_1006_; lean_object* v_res_1007_; 
v_anchorPrefix_boxed_1006_ = lean_unbox_uint64(v_anchorPrefix_1002_);
lean_dec_ref(v_anchorPrefix_1002_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix(v_numDigits_1001_, v_anchorPrefix_boxed_1006_, v_a_1003_, v_a_1004_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
lean_dec(v_numDigits_1001_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntax___redArg(lean_object* v_numDigits_1008_, uint64_t v_anchor_1009_, lean_object* v_a_1010_){
_start:
{
uint64_t v___x_1012_; uint64_t v___x_1013_; uint64_t v___x_1014_; uint64_t v___x_1015_; uint64_t v___x_1016_; uint64_t v_anchorPrefix_1017_; 
v___x_1012_ = 64ULL;
v___x_1013_ = lean_uint64_of_nat(v_numDigits_1008_);
v___x_1014_ = 2ULL;
v___x_1015_ = lean_uint64_shift_left(v___x_1013_, v___x_1014_);
v___x_1016_ = lean_uint64_sub(v___x_1012_, v___x_1015_);
v_anchorPrefix_1017_ = lean_uint64_shift_right(v_anchor_1009_, v___x_1016_);
return l_Lean_Meta_Grind_mkAnchorSyntaxFromPrefix___redArg(v_numDigits_1008_, v_anchorPrefix_1017_, v_a_1010_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntax___redArg___boxed(lean_object* v_numDigits_1020_, lean_object* v_anchor_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_){
_start:
{
uint64_t v_anchor_boxed_1024_; lean_object* v_res_1025_; 
v_anchor_boxed_1024_ = lean_unbox_uint64(v_anchor_1021_);
lean_dec_ref(v_anchor_1021_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkAnchorSyntax___redArg(v_numDigits_1020_, v_anchor_boxed_1024_, v_a_1022_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec_ref(v_a_1022_);
lean_dec(v_numDigits_1020_);
return v_res_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntax(lean_object* v_numDigits_1026_, uint64_t v_anchor_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
return l_Lean_Meta_Grind_mkAnchorSyntax___redArg(v_numDigits_1026_, v_anchor_1027_, v_a_1028_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkAnchorSyntax___boxed(lean_object* v_numDigits_1033_, lean_object* v_anchor_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
uint64_t v_anchor_boxed_1038_; lean_object* v_res_1039_; 
v_anchor_boxed_1038_ = lean_unbox_uint64(v_anchor_1034_);
lean_dec_ref(v_anchor_1034_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkAnchorSyntax(v_numDigits_1033_, v_anchor_boxed_1038_, v_a_1035_, v_a_1036_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_numDigits_1033_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitInfo_getAnchor(lean_object* v_s_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v_s_1040_);
return l_Lean_Meta_Grind_getAnchor(v___x_1051_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitInfo_getAnchor___boxed(lean_object* v_s_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_){
_start:
{
lean_object* v_res_1065_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getAnchor(v_s_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec_ref(v_a_1058_);
lean_dec(v_a_1057_);
lean_dec_ref(v_a_1056_);
lean_dec(v_a_1055_);
lean_dec_ref(v_s_1054_);
return v_res_1065_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
}
#ifdef __cplusplus
}
#endif
