// Lean compiler output
// Module: Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure
// Imports: public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred import Init.Omega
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
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Bool_toNat(uint8_t);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Std_Tactic_BVDecide_instHashableBVBit_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed(lean_object*, lean_object*);
uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVPred_bitblast(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg();
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0_value;
static const lean_closure_object l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__1_value;
static const lean_closure_object l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instBEqOfDecidableEq___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__1_value)} };
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkOrCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkXorCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkIfCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkBEqCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__0_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblast(lean_object*);
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0, &l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1, &l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__1);
v___x_8_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
lean_ctor_set(v___x_8_, 1, v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg(){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2, &l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___boxed(lean_object* v___dummy_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg();
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty(lean_object* v_aig_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2, &l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___boxed(lean_object* v_aig_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty(v_aig_15_);
lean_dec_ref(v_aig_15_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg(lean_object* v_cache_21_, lean_object* v_expr_22_, lean_object* v_ref_23_){
_start:
{
lean_object* v_exprs_24_; lean_object* v_map_25_; lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_41_; 
v_exprs_24_ = lean_ctor_get(v_cache_21_, 0);
v_map_25_ = lean_ctor_get(v_cache_21_, 1);
v_isSharedCheck_41_ = !lean_is_exclusive(v_cache_21_);
if (v_isSharedCheck_41_ == 0)
{
v___x_27_ = v_cache_21_;
v_isShared_28_ = v_isSharedCheck_41_;
goto v_resetjp_26_;
}
else
{
lean_inc(v_map_25_);
lean_inc(v_exprs_24_);
lean_dec(v_cache_21_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_41_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
lean_object* v_gate_29_; uint8_t v_invert_30_; lean_object* v___f_31_; lean_object* v___f_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_39_; 
v_gate_29_ = lean_ctor_get(v_ref_23_, 0);
v_invert_30_ = lean_ctor_get_uint8(v_ref_23_, sizeof(void*)*1);
v___f_31_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0));
v___f_32_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2));
v___x_33_ = lean_unsigned_to_nat(2u);
v___x_34_ = lean_nat_mul(v_gate_29_, v___x_33_);
v___x_35_ = l_Bool_toNat(v_invert_30_);
v___x_36_ = lean_nat_lor(v___x_34_, v___x_35_);
lean_dec(v___x_35_);
lean_dec(v___x_34_);
v___x_37_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_32_, v___f_31_, v_map_25_, v_expr_22_, v___x_36_);
if (v_isShared_28_ == 0)
{
lean_ctor_set(v___x_27_, 1, v___x_37_);
v___x_39_ = v___x_27_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_exprs_24_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v___x_37_);
v___x_39_ = v_reuseFailAlloc_40_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
return v___x_39_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___boxed(lean_object* v_cache_42_, lean_object* v_expr_43_, lean_object* v_ref_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg(v_cache_42_, v_expr_43_, v_ref_44_);
lean_dec_ref(v_ref_44_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert(lean_object* v_aig_46_, lean_object* v_cache_47_, lean_object* v_expr_48_, lean_object* v_ref_49_){
_start:
{
lean_object* v_exprs_50_; lean_object* v_map_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_67_; 
v_exprs_50_ = lean_ctor_get(v_cache_47_, 0);
v_map_51_ = lean_ctor_get(v_cache_47_, 1);
v_isSharedCheck_67_ = !lean_is_exclusive(v_cache_47_);
if (v_isSharedCheck_67_ == 0)
{
v___x_53_ = v_cache_47_;
v_isShared_54_ = v_isSharedCheck_67_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_map_51_);
lean_inc(v_exprs_50_);
lean_dec(v_cache_47_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_67_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v_gate_55_; uint8_t v_invert_56_; lean_object* v___f_57_; lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_65_; 
v_gate_55_ = lean_ctor_get(v_ref_49_, 0);
v_invert_56_ = lean_ctor_get_uint8(v_ref_49_, sizeof(void*)*1);
v___f_57_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0));
v___f_58_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2));
v___x_59_ = lean_unsigned_to_nat(2u);
v___x_60_ = lean_nat_mul(v_gate_55_, v___x_59_);
v___x_61_ = l_Bool_toNat(v_invert_56_);
v___x_62_ = lean_nat_lor(v___x_60_, v___x_61_);
lean_dec(v___x_61_);
lean_dec(v___x_60_);
v___x_63_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_58_, v___f_57_, v_map_51_, v_expr_48_, v___x_62_);
if (v_isShared_54_ == 0)
{
lean_ctor_set(v___x_53_, 1, v___x_63_);
v___x_65_ = v___x_53_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v_exprs_50_);
lean_ctor_set(v_reuseFailAlloc_66_, 1, v___x_63_);
v___x_65_ = v_reuseFailAlloc_66_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
return v___x_65_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___boxed(lean_object* v_aig_68_, lean_object* v_cache_69_, lean_object* v_expr_70_, lean_object* v_ref_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert(v_aig_68_, v_cache_69_, v_expr_70_, v_ref_71_);
lean_dec_ref(v_ref_71_);
lean_dec_ref(v_aig_68_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___redArg(lean_object* v_cache_73_, lean_object* v_expr_74_){
_start:
{
lean_object* v_map_75_; lean_object* v___f_76_; lean_object* v___f_77_; lean_object* v___x_78_; 
v_map_75_ = lean_ctor_get(v_cache_73_, 1);
v___f_76_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0));
v___f_77_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2));
v___x_78_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_77_, v___f_76_, v_map_75_, v_expr_74_);
if (!lean_is_scalar(v___x_78_))
{
lean_object* v_val_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_97_; 
v_val_80_ = lean_ctor_get(v___x_78_, 0);
v_isSharedCheck_97_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_97_ == 0)
{
v___x_82_ = v___x_78_;
v_isShared_83_ = v_isSharedCheck_97_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_val_80_);
lean_dec(v___x_78_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_97_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___y_87_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = lean_nat_shiftr(v_val_80_, v___x_84_);
v___x_92_ = lean_nat_land(v___x_84_, v_val_80_);
lean_dec(v_val_80_);
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = lean_nat_dec_eq(v___x_92_, v___x_93_);
lean_dec(v___x_92_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; 
v___x_95_ = 1;
v___y_87_ = v___x_95_;
goto v___jp_86_;
}
else
{
uint8_t v___x_96_; 
v___x_96_ = 0;
v___y_87_ = v___x_96_;
goto v___jp_86_;
}
v___jp_86_:
{
lean_object* v___x_88_; lean_object* v___x_90_; 
v___x_88_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_88_, 0, v___x_85_);
lean_ctor_set_uint8(v___x_88_, sizeof(void*)*1, v___y_87_);
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 0, v___x_88_);
v___x_90_ = v___x_82_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_88_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
}
else
{
lean_object* v___x_79_; 
v___x_79_ = lean_box(0);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___redArg___boxed(lean_object* v_cache_98_, lean_object* v_expr_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___redArg(v_cache_98_, v_expr_99_);
lean_dec_ref(v_cache_98_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f(lean_object* v_aig_101_, lean_object* v_cache_102_, lean_object* v_expr_103_){
_start:
{
lean_object* v_map_104_; lean_object* v___f_105_; lean_object* v___f_106_; lean_object* v___x_107_; 
v_map_104_ = lean_ctor_get(v_cache_102_, 1);
v___f_105_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__0));
v___f_106_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_insert___redArg___closed__2));
v___x_107_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_106_, v___f_105_, v_map_104_, v_expr_103_);
if (!lean_is_scalar(v___x_107_))
{
lean_object* v_val_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_126_; 
v_val_109_ = lean_ctor_get(v___x_107_, 0);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_126_ == 0)
{
v___x_111_ = v___x_107_;
v_isShared_112_ = v_isSharedCheck_126_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_val_109_);
lean_dec(v___x_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_126_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v___y_116_; lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_113_ = lean_unsigned_to_nat(1u);
v___x_114_ = lean_nat_shiftr(v_val_109_, v___x_113_);
v___x_121_ = lean_nat_land(v___x_113_, v_val_109_);
lean_dec(v_val_109_);
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = lean_nat_dec_eq(v___x_121_, v___x_122_);
lean_dec(v___x_121_);
if (v___x_123_ == 0)
{
uint8_t v___x_124_; 
v___x_124_ = 1;
v___y_116_ = v___x_124_;
goto v___jp_115_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 0;
v___y_116_ = v___x_125_;
goto v___jp_115_;
}
v___jp_115_:
{
lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_117_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_117_, 0, v___x_114_);
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*1, v___y_116_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_117_);
v___x_119_ = v___x_111_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_117_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
}
}
else
{
lean_object* v___x_108_; 
v___x_108_ = lean_box(0);
return v___x_108_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f___boxed(lean_object* v_aig_127_, lean_object* v_cache_128_, lean_object* v_expr_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_get_x3f(v_aig_127_, v_cache_128_, v_expr_129_);
lean_dec_ref(v_cache_128_);
lean_dec_ref(v_aig_127_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast___redArg(lean_object* v_cache_131_){
_start:
{
lean_object* v_exprs_132_; lean_object* v_map_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_140_; 
v_exprs_132_ = lean_ctor_get(v_cache_131_, 0);
v_map_133_ = lean_ctor_get(v_cache_131_, 1);
v_isSharedCheck_140_ = !lean_is_exclusive(v_cache_131_);
if (v_isSharedCheck_140_ == 0)
{
v___x_135_ = v_cache_131_;
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_map_133_);
lean_inc(v_exprs_132_);
lean_dec(v_cache_131_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___x_138_; 
if (v_isShared_136_ == 0)
{
v___x_138_ = v___x_135_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_exprs_132_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_map_133_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast(lean_object* v_aig1_141_, lean_object* v_aig2_142_, lean_object* v_cache_143_, lean_object* v_h_144_){
_start:
{
lean_object* v_exprs_145_; lean_object* v_map_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_153_; 
v_exprs_145_ = lean_ctor_get(v_cache_143_, 0);
v_map_146_ = lean_ctor_get(v_cache_143_, 1);
v_isSharedCheck_153_ = !lean_is_exclusive(v_cache_143_);
if (v_isSharedCheck_153_ == 0)
{
v___x_148_ = v_cache_143_;
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_map_146_);
lean_inc(v_exprs_145_);
lean_dec(v_cache_143_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_exprs_145_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_map_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast___boxed(lean_object* v_aig1_154_, lean_object* v_aig2_155_, lean_object* v_cache_156_, lean_object* v_h_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_cast(v_aig1_154_, v_aig2_155_, v_cache_156_, v_h_157_);
lean_dec_ref(v_aig2_155_);
lean_dec_ref(v_aig1_154_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21___redArg(lean_object* v_a_159_, lean_object* v_b_160_, lean_object* v_x_161_){
_start:
{
if (!lean_is_scalar(v_x_161_))
{
lean_object* v_key_162_; lean_object* v_value_163_; lean_object* v_tail_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_177_; 
v_key_162_ = lean_ctor_get(v_x_161_, 0);
v_value_163_ = lean_ctor_get(v_x_161_, 1);
v_tail_164_ = lean_ctor_get(v_x_161_, 2);
v_isSharedCheck_177_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_177_ == 0)
{
v___x_166_ = v_x_161_;
v_isShared_167_ = v_isSharedCheck_177_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_tail_164_);
lean_inc(v_value_163_);
lean_inc(v_key_162_);
lean_dec(v_x_161_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_177_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed), 2, 0);
lean_inc(v_a_159_);
lean_inc(v_key_162_);
v___x_169_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v___x_168_, v_key_162_, v_a_159_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_172_; 
v___x_170_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21___redArg(v_a_159_, v_b_160_, v_tail_164_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 2, v___x_170_);
v___x_172_ = v___x_166_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_key_162_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_value_163_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
else
{
lean_object* v___x_175_; 
lean_dec(v_value_163_);
lean_dec(v_key_162_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v_b_160_);
lean_ctor_set(v___x_166_, 0, v_a_159_);
v___x_175_ = v___x_166_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_a_159_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_b_160_);
lean_ctor_set(v_reuseFailAlloc_176_, 2, v_tail_164_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
else
{
lean_dec(v_b_160_);
lean_dec(v_a_159_);
return v_x_161_;
}
}
}
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(lean_object* v_t_178_){
_start:
{
switch(lean_obj_tag(v_t_178_))
{
case 0:
{
uint64_t v___x_179_; 
v___x_179_ = 0ULL;
return v___x_179_;
}
case 1:
{
lean_object* v_idx_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; 
v_idx_180_ = lean_ctor_get(v_t_178_, 0);
v___x_181_ = 1ULL;
v___x_182_ = l_Std_Tactic_BVDecide_instHashableBVBit_hash(v_idx_180_);
v___x_183_ = lean_uint64_mix_hash(v___x_181_, v___x_182_);
return v___x_183_;
}
case 2:
{
lean_object* v_l_184_; lean_object* v_r_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v___x_189_; uint64_t v___x_190_; 
v_l_184_ = lean_ctor_get(v_t_178_, 0);
v_r_185_ = lean_ctor_get(v_t_178_, 1);
v___x_186_ = 2ULL;
v___x_187_ = lean_uint64_of_nat(v_l_184_);
v___x_188_ = lean_uint64_mix_hash(v___x_186_, v___x_187_);
v___x_189_ = lean_uint64_of_nat(v_r_185_);
v___x_190_ = lean_uint64_mix_hash(v___x_188_, v___x_189_);
return v___x_190_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15___boxed(lean_object* v_t_191_){
_start:
{
uint64_t v_res_192_; lean_object* v_r_193_; 
v_res_192_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(v_t_191_);
lean_dec(v_t_191_);
v_r_193_ = lean_box_uint64(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg(lean_object* v_a_194_, lean_object* v_x_195_){
_start:
{
if (!lean_is_scalar(v_x_195_))
{
lean_object* v_key_197_; lean_object* v_tail_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_key_197_ = lean_ctor_get(v_x_195_, 0);
lean_inc(v_key_197_);
v_tail_198_ = lean_ctor_get(v_x_195_, 2);
lean_inc(v_tail_198_);
lean_dec_ref_known(v_x_195_, 3);
v___x_199_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed), 2, 0);
lean_inc(v_a_194_);
v___x_200_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v___x_199_, v_key_197_, v_a_194_);
if (v___x_200_ == 0)
{
v_x_195_ = v_tail_198_;
goto _start;
}
else
{
lean_dec(v_tail_198_);
lean_dec(v_a_194_);
return v___x_200_;
}
}
else
{
uint8_t v___x_196_; 
lean_dec(v_a_194_);
v___x_196_ = 0;
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg___boxed(lean_object* v_a_202_, lean_object* v_x_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg(v_a_202_, v_x_203_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22___redArg(lean_object* v_x_206_, lean_object* v_x_207_){
_start:
{
if (!lean_is_scalar(v_x_207_))
{
lean_object* v_key_208_; lean_object* v_value_209_; lean_object* v_tail_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_233_; 
v_key_208_ = lean_ctor_get(v_x_207_, 0);
v_value_209_ = lean_ctor_get(v_x_207_, 1);
v_tail_210_ = lean_ctor_get(v_x_207_, 2);
v_isSharedCheck_233_ = !lean_is_exclusive(v_x_207_);
if (v_isSharedCheck_233_ == 0)
{
v___x_212_ = v_x_207_;
v_isShared_213_ = v_isSharedCheck_233_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_tail_210_);
lean_inc(v_value_209_);
lean_inc(v_key_208_);
lean_dec(v_x_207_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_233_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; uint64_t v___x_215_; uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v_fold_218_; uint64_t v___x_219_; uint64_t v___x_220_; uint64_t v___x_221_; size_t v___x_222_; size_t v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_214_ = lean_array_get_size(v_x_206_);
v___x_215_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(v_key_208_);
v___x_216_ = 32ULL;
v___x_217_ = lean_uint64_shift_right(v___x_215_, v___x_216_);
v_fold_218_ = lean_uint64_xor(v___x_215_, v___x_217_);
v___x_219_ = 16ULL;
v___x_220_ = lean_uint64_shift_right(v_fold_218_, v___x_219_);
v___x_221_ = lean_uint64_xor(v_fold_218_, v___x_220_);
v___x_222_ = lean_uint64_to_usize(v___x_221_);
v___x_223_ = lean_usize_of_nat(v___x_214_);
v___x_224_ = ((size_t)1ULL);
v___x_225_ = lean_usize_sub(v___x_223_, v___x_224_);
v___x_226_ = lean_usize_land(v___x_222_, v___x_225_);
v___x_227_ = lean_array_uget_borrowed(v_x_206_, v___x_226_);
lean_inc(v___x_227_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 2, v___x_227_);
v___x_229_ = v___x_212_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_key_208_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_value_209_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v___x_227_);
v___x_229_ = v_reuseFailAlloc_232_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_230_; 
v___x_230_ = lean_array_uset(v_x_206_, v___x_226_, v___x_229_);
v_x_206_ = v___x_230_;
v_x_207_ = v_tail_210_;
goto _start;
}
}
}
else
{
return v_x_206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21___redArg(lean_object* v_i_234_, lean_object* v_source_235_, lean_object* v_target_236_){
_start:
{
lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_array_get_size(v_source_235_);
v___x_238_ = lean_nat_dec_lt(v_i_234_, v___x_237_);
if (v___x_238_ == 0)
{
lean_dec_ref(v_source_235_);
lean_dec(v_i_234_);
return v_target_236_;
}
else
{
lean_object* v_xs_239_; lean_object* v_es_240_; lean_object* v___x_241_; lean_object* v_source_242_; lean_object* v_target_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v_xs_239_ = lean_ensure_exclusive_array(v_source_235_);
v_es_240_ = lean_array_fget_borrowed(v_xs_239_, v_i_234_);
v___x_241_ = lean_box(0);
v_source_242_ = lean_array_fset_exclusive_no_dec(v_xs_239_, v_i_234_, v___x_241_);
v_target_243_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22___redArg(v_target_236_, v_es_240_);
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = lean_nat_add(v_i_234_, v___x_244_);
lean_dec(v_i_234_);
v_i_234_ = v___x_245_;
v_source_235_ = v_source_242_;
v_target_236_ = v_target_243_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20___redArg(lean_object* v_data_247_){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v_nbuckets_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_248_ = lean_array_get_size(v_data_247_);
v___x_249_ = lean_unsigned_to_nat(2u);
v_nbuckets_250_ = lean_nat_mul(v___x_248_, v___x_249_);
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_box(0);
v___x_253_ = lean_mk_array(v_nbuckets_250_, v___x_252_);
v___x_254_ = lean_array_propagate_mark(v_data_247_, v___x_253_);
v___x_255_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21___redArg(v___x_251_, v_data_247_, v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11___redArg(lean_object* v_m_256_, lean_object* v_a_257_, lean_object* v_b_258_){
_start:
{
lean_object* v_size_259_; lean_object* v_buckets_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_303_; 
v_size_259_ = lean_ctor_get(v_m_256_, 0);
v_buckets_260_ = lean_ctor_get(v_m_256_, 1);
v_isSharedCheck_303_ = !lean_is_exclusive(v_m_256_);
if (v_isSharedCheck_303_ == 0)
{
v___x_262_ = v_m_256_;
v_isShared_263_ = v_isSharedCheck_303_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_buckets_260_);
lean_inc(v_size_259_);
lean_dec(v_m_256_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_303_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; uint64_t v___x_265_; uint64_t v___x_266_; uint64_t v___x_267_; uint64_t v_fold_268_; uint64_t v___x_269_; uint64_t v___x_270_; uint64_t v___x_271_; size_t v___x_272_; size_t v___x_273_; size_t v___x_274_; size_t v___x_275_; size_t v___x_276_; lean_object* v_bkt_277_; uint8_t v___x_278_; 
v___x_264_ = lean_array_get_size(v_buckets_260_);
v___x_265_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(v_a_257_);
v___x_266_ = 32ULL;
v___x_267_ = lean_uint64_shift_right(v___x_265_, v___x_266_);
v_fold_268_ = lean_uint64_xor(v___x_265_, v___x_267_);
v___x_269_ = 16ULL;
v___x_270_ = lean_uint64_shift_right(v_fold_268_, v___x_269_);
v___x_271_ = lean_uint64_xor(v_fold_268_, v___x_270_);
v___x_272_ = lean_uint64_to_usize(v___x_271_);
v___x_273_ = lean_usize_of_nat(v___x_264_);
v___x_274_ = ((size_t)1ULL);
v___x_275_ = lean_usize_sub(v___x_273_, v___x_274_);
v___x_276_ = lean_usize_land(v___x_272_, v___x_275_);
v_bkt_277_ = lean_array_uget_borrowed(v_buckets_260_, v___x_276_);
lean_inc(v_bkt_277_);
lean_inc(v_a_257_);
v___x_278_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg(v_a_257_, v_bkt_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; lean_object* v_size_x27_280_; lean_object* v___x_281_; lean_object* v_buckets_x27_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_279_ = lean_unsigned_to_nat(1u);
v_size_x27_280_ = lean_nat_add(v_size_259_, v___x_279_);
lean_dec(v_size_259_);
lean_inc(v_bkt_277_);
v___x_281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_281_, 0, v_a_257_);
lean_ctor_set(v___x_281_, 1, v_b_258_);
lean_ctor_set(v___x_281_, 2, v_bkt_277_);
v_buckets_x27_282_ = lean_array_uset(v_buckets_260_, v___x_276_, v___x_281_);
v___x_283_ = lean_unsigned_to_nat(4u);
v___x_284_ = lean_nat_mul(v_size_x27_280_, v___x_283_);
v___x_285_ = lean_unsigned_to_nat(3u);
v___x_286_ = lean_nat_div(v___x_284_, v___x_285_);
lean_dec(v___x_284_);
v___x_287_ = lean_array_get_size(v_buckets_x27_282_);
v___x_288_ = lean_nat_dec_le(v___x_286_, v___x_287_);
lean_dec(v___x_286_);
if (v___x_288_ == 0)
{
lean_object* v_val_289_; lean_object* v___x_291_; 
v_val_289_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20___redArg(v_buckets_x27_282_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v_val_289_);
lean_ctor_set(v___x_262_, 0, v_size_x27_280_);
v___x_291_ = v___x_262_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_size_x27_280_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_val_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
else
{
lean_object* v___x_294_; 
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v_buckets_x27_282_);
lean_ctor_set(v___x_262_, 0, v_size_x27_280_);
v___x_294_ = v___x_262_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v_size_x27_280_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_buckets_x27_282_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
}
else
{
lean_object* v___x_296_; lean_object* v_buckets_x27_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_301_; 
lean_inc(v_bkt_277_);
v___x_296_ = lean_box(0);
v_buckets_x27_297_ = lean_array_uset(v_buckets_260_, v___x_276_, v___x_296_);
v___x_298_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21___redArg(v_a_257_, v_b_258_, v_bkt_277_);
v___x_299_ = lean_array_uset(v_buckets_x27_297_, v___x_276_, v___x_298_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_299_);
v___x_301_ = v___x_262_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_size_259_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v___x_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10(lean_object* v_aig_304_, lean_object* v_ref_305_){
_start:
{
lean_object* v_gate_306_; uint8_t v_invert_307_; lean_object* v_decls_308_; lean_object* v_decl_309_; 
v_gate_306_ = lean_ctor_get(v_ref_305_, 0);
v_invert_307_ = lean_ctor_get_uint8(v_ref_305_, sizeof(void*)*1);
v_decls_308_ = lean_ctor_get(v_aig_304_, 0);
v_decl_309_ = lean_array_fget_borrowed(v_decls_308_, v_gate_306_);
if (lean_obj_tag(v_decl_309_) == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = lean_box(v_invert_307_);
v___x_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
return v___x_311_;
}
else
{
lean_object* v___x_312_; 
v___x_312_ = lean_box(0);
return v___x_312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10___boxed(lean_object* v_aig_313_, lean_object* v_ref_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10(v_aig_313_, v_ref_314_);
lean_dec_ref(v_ref_314_);
lean_dec_ref(v_aig_313_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16___redArg(lean_object* v_a_316_, lean_object* v_x_317_){
_start:
{
if (!lean_is_scalar(v_x_317_))
{
lean_object* v_key_319_; lean_object* v_value_320_; lean_object* v_tail_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
v_key_319_ = lean_ctor_get(v_x_317_, 0);
lean_inc(v_key_319_);
v_value_320_ = lean_ctor_get(v_x_317_, 1);
lean_inc(v_value_320_);
v_tail_321_ = lean_ctor_get(v_x_317_, 2);
lean_inc(v_tail_321_);
lean_dec_ref_known(v_x_317_, 3);
v___x_322_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed), 2, 0);
lean_inc(v_a_316_);
v___x_323_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v___x_322_, v_key_319_, v_a_316_);
if (v___x_323_ == 0)
{
lean_dec(v_value_320_);
v_x_317_ = v_tail_321_;
goto _start;
}
else
{
lean_object* v___x_325_; 
lean_dec(v_tail_321_);
lean_dec(v_a_316_);
v___x_325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_325_, 0, v_value_320_);
return v___x_325_;
}
}
else
{
lean_object* v___x_318_; 
lean_dec(v_a_316_);
v___x_318_ = lean_box(0);
return v___x_318_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg(lean_object* v_m_326_, lean_object* v_a_327_){
_start:
{
lean_object* v_buckets_328_; lean_object* v___x_329_; uint64_t v___x_330_; uint64_t v___x_331_; uint64_t v___x_332_; uint64_t v_fold_333_; uint64_t v___x_334_; uint64_t v___x_335_; uint64_t v___x_336_; size_t v___x_337_; size_t v___x_338_; size_t v___x_339_; size_t v___x_340_; size_t v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v_buckets_328_ = lean_ctor_get(v_m_326_, 1);
v___x_329_ = lean_array_get_size(v_buckets_328_);
v___x_330_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__15(v_a_327_);
v___x_331_ = 32ULL;
v___x_332_ = lean_uint64_shift_right(v___x_330_, v___x_331_);
v_fold_333_ = lean_uint64_xor(v___x_330_, v___x_332_);
v___x_334_ = 16ULL;
v___x_335_ = lean_uint64_shift_right(v_fold_333_, v___x_334_);
v___x_336_ = lean_uint64_xor(v_fold_333_, v___x_335_);
v___x_337_ = lean_uint64_to_usize(v___x_336_);
v___x_338_ = lean_usize_of_nat(v___x_329_);
v___x_339_ = ((size_t)1ULL);
v___x_340_ = lean_usize_sub(v___x_338_, v___x_339_);
v___x_341_ = lean_usize_land(v___x_337_, v___x_340_);
v___x_342_ = lean_array_uget_borrowed(v_buckets_328_, v___x_341_);
lean_inc(v___x_342_);
v___x_343_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16___redArg(v_a_327_, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg___boxed(lean_object* v_m_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg(v_m_344_, v_a_345_);
lean_dec_ref(v_m_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7(lean_object* v_aig_350_, lean_object* v_input_351_){
_start:
{
lean_object* v_lhs_352_; lean_object* v_rhs_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_435_; 
v_lhs_352_ = lean_ctor_get(v_input_351_, 0);
v_rhs_353_ = lean_ctor_get(v_input_351_, 1);
v_isSharedCheck_435_ = !lean_is_exclusive(v_input_351_);
if (v_isSharedCheck_435_ == 0)
{
v___x_355_ = v_input_351_;
v_isShared_356_ = v_isSharedCheck_435_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_rhs_353_);
lean_inc(v_lhs_352_);
lean_dec(v_input_351_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_435_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v_decls_357_; lean_object* v_cache_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_434_; 
v_decls_357_ = lean_ctor_get(v_aig_350_, 0);
v_cache_358_ = lean_ctor_get(v_aig_350_, 1);
v_isSharedCheck_434_ = !lean_is_exclusive(v_aig_350_);
if (v_isSharedCheck_434_ == 0)
{
v___x_360_ = v_aig_350_;
v_isShared_361_ = v_isSharedCheck_434_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_cache_358_);
lean_inc(v_decls_357_);
lean_dec(v_aig_350_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_434_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v_gate_362_; uint8_t v_invert_363_; lean_object* v_gate_364_; uint8_t v_invert_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_decl_374_; 
v_gate_362_ = lean_ctor_get(v_lhs_352_, 0);
lean_inc(v_gate_362_);
v_invert_363_ = lean_ctor_get_uint8(v_lhs_352_, sizeof(void*)*1);
v_gate_364_ = lean_ctor_get(v_rhs_353_, 0);
v_invert_365_ = lean_ctor_get_uint8(v_rhs_353_, sizeof(void*)*1);
v___x_366_ = lean_unsigned_to_nat(2u);
v___x_367_ = lean_nat_mul(v_gate_362_, v___x_366_);
v___x_368_ = l_Bool_toNat(v_invert_363_);
v___x_369_ = lean_nat_lor(v___x_367_, v___x_368_);
lean_dec(v___x_368_);
lean_dec(v___x_367_);
v___x_370_ = lean_nat_mul(v_gate_364_, v___x_366_);
v___x_371_ = l_Bool_toNat(v_invert_365_);
v___x_372_ = lean_nat_lor(v___x_370_, v___x_371_);
lean_dec(v___x_371_);
lean_dec(v___x_370_);
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 2);
lean_ctor_set(v___x_355_, 1, v___x_372_);
lean_ctor_set(v___x_355_, 0, v___x_369_);
v_decl_374_ = v___x_355_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v___x_372_);
v_decl_374_ = v_reuseFailAlloc_433_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; 
lean_inc_ref(v_decl_374_);
v___x_375_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg(v_cache_358_, v_decl_374_);
if (!lean_is_scalar(v___x_375_))
{
lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_431_; 
lean_dec_ref(v_decl_374_);
lean_dec(v_gate_362_);
lean_dec_ref(v_lhs_352_);
v_isSharedCheck_431_ = !lean_is_exclusive(v_rhs_353_);
if (v_isSharedCheck_431_ == 0)
{
lean_object* v_unused_432_; 
v_unused_432_ = lean_ctor_get(v_rhs_353_, 0);
lean_dec(v_unused_432_);
v___x_420_ = v_rhs_353_;
v_isShared_421_ = v_isSharedCheck_431_;
goto v_resetjp_419_;
}
else
{
lean_dec(v_rhs_353_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_431_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v_val_422_; lean_object* v___x_424_; 
v_val_422_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_val_422_);
lean_dec_ref_known(v___x_375_, 1);
if (v_isShared_361_ == 0)
{
v___x_424_ = v___x_360_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_decls_357_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_cache_358_);
v___x_424_ = v_reuseFailAlloc_430_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
uint8_t v___x_425_; lean_object* v___x_427_; 
v___x_425_ = 0;
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 0, v_val_422_);
v___x_427_ = v___x_420_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v_val_422_);
v___x_427_ = v_reuseFailAlloc_429_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_428_; 
lean_ctor_set_uint8(v___x_427_, sizeof(void*)*1, v___x_425_);
v___x_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_428_, 0, v___x_424_);
lean_ctor_set(v___x_428_, 1, v___x_427_);
return v___x_428_;
}
}
}
}
else
{
lean_object* v___x_377_; 
lean_inc(v_gate_364_);
lean_inc_ref(v_cache_358_);
lean_inc_ref(v_decls_357_);
if (v_isShared_361_ == 0)
{
v___x_377_ = v___x_360_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_decls_357_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_cache_358_);
v___x_377_ = v_reuseFailAlloc_418_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
uint8_t v___y_379_; lean_object* v_lhsVal_392_; lean_object* v_rhsVal_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_416_; 
v_lhsVal_392_ = l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10(v___x_377_, v_lhs_352_);
lean_dec_ref(v_lhs_352_);
v_rhsVal_393_ = l_Std_Internal_Sat_AIG_getConstant___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__10(v___x_377_, v_rhs_353_);
v_isSharedCheck_416_ = !lean_is_exclusive(v_rhs_353_);
if (v_isSharedCheck_416_ == 0)
{
lean_object* v_unused_417_; 
v_unused_417_ = lean_ctor_get(v_rhs_353_, 0);
lean_dec(v_unused_417_);
v___x_395_ = v_rhs_353_;
v_isShared_396_ = v_isSharedCheck_416_;
goto v_resetjp_394_;
}
else
{
lean_dec(v_rhs_353_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_416_;
goto v_resetjp_394_;
}
v___jp_378_:
{
lean_object* v___x_380_; lean_object* v_ref_381_; lean_object* v___x_382_; 
v___x_380_ = lean_unsigned_to_nat(0u);
v_ref_381_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_ref_381_, 0, v___x_380_);
lean_ctor_set_uint8(v_ref_381_, sizeof(void*)*1, v___y_379_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_377_);
lean_ctor_set(v___x_382_, 1, v_ref_381_);
return v___x_382_;
}
v___jp_383_:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_384_, 0, v_gate_362_);
lean_ctor_set_uint8(v___x_384_, sizeof(void*)*1, v_invert_363_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_377_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
return v___x_385_;
}
v___jp_386_:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_387_, 0, v_gate_364_);
lean_ctor_set_uint8(v___x_387_, sizeof(void*)*1, v_invert_365_);
v___x_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_377_);
lean_ctor_set(v___x_388_, 1, v___x_387_);
return v___x_388_;
}
v___jp_389_:
{
lean_object* v_ref_390_; lean_object* v___x_391_; 
v_ref_390_ = ((lean_object*)(l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7___closed__0));
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_377_);
lean_ctor_set(v___x_391_, 1, v_ref_390_);
return v___x_391_;
}
v_resetjp_394_:
{
if (lean_obj_tag(v_lhsVal_392_) == 1)
{
lean_object* v_val_397_; uint8_t v___x_398_; 
lean_del_object(v___x_395_);
lean_dec_ref(v_decl_374_);
lean_dec(v_gate_362_);
lean_dec_ref(v_cache_358_);
lean_dec_ref(v_decls_357_);
v_val_397_ = lean_ctor_get(v_lhsVal_392_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v_lhsVal_392_, 1);
v___x_398_ = lean_unbox(v_val_397_);
lean_dec(v_val_397_);
if (v___x_398_ == 0)
{
lean_dec(v_rhsVal_393_);
lean_dec(v_gate_364_);
goto v___jp_389_;
}
else
{
if (lean_obj_tag(v_rhsVal_393_) == 1)
{
lean_object* v_val_399_; uint8_t v___x_400_; 
v_val_399_ = lean_ctor_get(v_rhsVal_393_, 0);
lean_inc(v_val_399_);
lean_dec_ref_known(v_rhsVal_393_, 1);
v___x_400_ = lean_unbox(v_val_399_);
lean_dec(v_val_399_);
if (v___x_400_ == 0)
{
lean_dec(v_gate_364_);
goto v___jp_389_;
}
else
{
goto v___jp_386_;
}
}
else
{
lean_dec(v_rhsVal_393_);
goto v___jp_386_;
}
}
}
else
{
lean_dec(v_lhsVal_392_);
if (lean_obj_tag(v_rhsVal_393_) == 1)
{
lean_object* v_val_401_; uint8_t v___x_402_; 
lean_dec_ref(v_decl_374_);
lean_dec(v_gate_364_);
lean_dec_ref(v_cache_358_);
lean_dec_ref(v_decls_357_);
v_val_401_ = lean_ctor_get(v_rhsVal_393_, 0);
lean_inc(v_val_401_);
lean_dec_ref_known(v_rhsVal_393_, 1);
v___x_402_ = lean_unbox(v_val_401_);
lean_dec(v_val_401_);
if (v___x_402_ == 0)
{
lean_del_object(v___x_395_);
lean_dec(v_gate_362_);
goto v___jp_389_;
}
else
{
lean_object* v___x_404_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 0, v_gate_362_);
v___x_404_ = v___x_395_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_gate_362_);
v___x_404_ = v_reuseFailAlloc_406_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; 
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*1, v_invert_363_);
v___x_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_377_);
lean_ctor_set(v___x_405_, 1, v___x_404_);
return v___x_405_;
}
}
}
else
{
uint8_t v___x_407_; 
lean_dec(v_rhsVal_393_);
v___x_407_ = lean_nat_dec_eq(v_gate_362_, v_gate_364_);
lean_dec(v_gate_364_);
if (v___x_407_ == 0)
{
lean_object* v_g_408_; lean_object* v_cache_409_; lean_object* v_decls_410_; lean_object* v___x_411_; lean_object* v___x_413_; 
lean_dec_ref(v___x_377_);
lean_dec(v_gate_362_);
v_g_408_ = lean_array_get_size(v_decls_357_);
lean_inc_ref(v_decl_374_);
v_cache_409_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11___redArg(v_cache_358_, v_decl_374_, v_g_408_);
v_decls_410_ = lean_array_push(v_decls_357_, v_decl_374_);
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v_decls_410_);
lean_ctor_set(v___x_411_, 1, v_cache_409_);
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 0, v_g_408_);
v___x_413_ = v___x_395_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v_g_408_);
v___x_413_ = v_reuseFailAlloc_415_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
lean_object* v___x_414_; 
lean_ctor_set_uint8(v___x_413_, sizeof(void*)*1, v___x_407_);
v___x_414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_411_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
return v___x_414_;
}
}
else
{
lean_del_object(v___x_395_);
lean_dec_ref(v_decl_374_);
lean_dec_ref(v_cache_358_);
lean_dec_ref(v_decls_357_);
if (v_invert_365_ == 0)
{
if (v_invert_363_ == 0)
{
goto v___jp_383_;
}
else
{
lean_dec(v_gate_362_);
v___y_379_ = v_invert_365_;
goto v___jp_378_;
}
}
else
{
if (v_invert_363_ == 0)
{
lean_dec(v_gate_362_);
v___y_379_ = v_invert_363_;
goto v___jp_378_;
}
else
{
goto v___jp_383_;
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(lean_object* v_aig_436_, lean_object* v_input_437_){
_start:
{
lean_object* v_lhs_438_; lean_object* v_rhs_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_454_; 
v_lhs_438_ = lean_ctor_get(v_input_437_, 0);
v_rhs_439_ = lean_ctor_get(v_input_437_, 1);
v_isSharedCheck_454_ = !lean_is_exclusive(v_input_437_);
if (v_isSharedCheck_454_ == 0)
{
v___x_441_ = v_input_437_;
v_isShared_442_ = v_isSharedCheck_454_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_rhs_439_);
lean_inc(v_lhs_438_);
lean_dec(v_input_437_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_454_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v_gate_443_; lean_object* v_gate_444_; uint8_t v___x_445_; 
v_gate_443_ = lean_ctor_get(v_lhs_438_, 0);
v_gate_444_ = lean_ctor_get(v_rhs_439_, 0);
v___x_445_ = lean_nat_dec_lt(v_gate_443_, v_gate_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_447_; 
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 1, v_lhs_438_);
lean_ctor_set(v___x_441_, 0, v_rhs_439_);
v___x_447_ = v___x_441_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_rhs_439_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_lhs_438_);
v___x_447_ = v_reuseFailAlloc_449_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; 
v___x_448_ = l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7(v_aig_436_, v___x_447_);
return v___x_448_;
}
}
else
{
lean_object* v___x_451_; 
if (v_isShared_442_ == 0)
{
v___x_451_ = v___x_441_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_lhs_438_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_rhs_439_);
v___x_451_ = v_reuseFailAlloc_453_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7(v_aig_436_, v___x_451_);
return v___x_452_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkOrCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__6(lean_object* v_aig_455_, lean_object* v_input_456_){
_start:
{
lean_object* v___y_458_; lean_object* v_lhs_498_; lean_object* v_rhs_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_543_; 
v_lhs_498_ = lean_ctor_get(v_input_456_, 0);
v_rhs_499_ = lean_ctor_get(v_input_456_, 1);
v_isSharedCheck_543_ = !lean_is_exclusive(v_input_456_);
if (v_isSharedCheck_543_ == 0)
{
v___x_501_ = v_input_456_;
v_isShared_502_ = v_isSharedCheck_543_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_rhs_499_);
lean_inc(v_lhs_498_);
lean_dec(v_input_456_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_543_;
goto v_resetjp_500_;
}
v___jp_457_:
{
lean_object* v_res_459_; lean_object* v_ref_460_; uint8_t v_invert_461_; 
v_res_459_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_455_, v___y_458_);
v_ref_460_ = lean_ctor_get(v_res_459_, 1);
lean_inc_ref(v_ref_460_);
v_invert_461_ = lean_ctor_get_uint8(v_ref_460_, sizeof(void*)*1);
if (v_invert_461_ == 0)
{
lean_object* v_aig_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_478_; 
v_aig_462_ = lean_ctor_get(v_res_459_, 0);
v_isSharedCheck_478_ = !lean_is_exclusive(v_res_459_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_res_459_, 1);
lean_dec(v_unused_479_);
v___x_464_ = v_res_459_;
v_isShared_465_ = v_isSharedCheck_478_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_aig_462_);
lean_dec(v_res_459_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_478_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v_gate_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_477_; 
v_gate_466_ = lean_ctor_get(v_ref_460_, 0);
v_isSharedCheck_477_ = !lean_is_exclusive(v_ref_460_);
if (v_isSharedCheck_477_ == 0)
{
v___x_468_ = v_ref_460_;
v_isShared_469_ = v_isSharedCheck_477_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_gate_466_);
lean_dec(v_ref_460_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_477_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
uint8_t v___x_470_; lean_object* v___x_472_; 
v___x_470_ = 1;
if (v_isShared_469_ == 0)
{
v___x_472_ = v___x_468_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v_gate_466_);
v___x_472_ = v_reuseFailAlloc_476_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_474_; 
lean_ctor_set_uint8(v___x_472_, sizeof(void*)*1, v___x_470_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_472_);
v___x_474_ = v___x_464_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_aig_462_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v___x_472_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
}
else
{
lean_object* v_aig_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_496_; 
v_aig_480_ = lean_ctor_get(v_res_459_, 0);
v_isSharedCheck_496_ = !lean_is_exclusive(v_res_459_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; 
v_unused_497_ = lean_ctor_get(v_res_459_, 1);
lean_dec(v_unused_497_);
v___x_482_ = v_res_459_;
v_isShared_483_ = v_isSharedCheck_496_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_aig_480_);
lean_dec(v_res_459_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_496_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v_gate_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_495_; 
v_gate_484_ = lean_ctor_get(v_ref_460_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v_ref_460_);
if (v_isSharedCheck_495_ == 0)
{
v___x_486_ = v_ref_460_;
v_isShared_487_ = v_isSharedCheck_495_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_gate_484_);
lean_dec(v_ref_460_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_495_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
uint8_t v___x_488_; lean_object* v___x_490_; 
v___x_488_ = 0;
if (v_isShared_487_ == 0)
{
v___x_490_ = v___x_486_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_gate_484_);
v___x_490_ = v_reuseFailAlloc_494_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_492_; 
lean_ctor_set_uint8(v___x_490_, sizeof(void*)*1, v___x_488_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v___x_490_);
v___x_492_ = v___x_482_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_aig_480_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v___x_490_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
}
}
}
}
v_resetjp_500_:
{
lean_object* v_gate_503_; uint8_t v_invert_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_542_; 
v_gate_503_ = lean_ctor_get(v_lhs_498_, 0);
v_invert_504_ = lean_ctor_get_uint8(v_lhs_498_, sizeof(void*)*1);
v_isSharedCheck_542_ = !lean_is_exclusive(v_lhs_498_);
if (v_isSharedCheck_542_ == 0)
{
v___x_506_ = v_lhs_498_;
v_isShared_507_ = v_isSharedCheck_542_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_gate_503_);
lean_dec(v_lhs_498_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_542_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
uint8_t v___x_508_; lean_object* v___y_510_; 
v___x_508_ = 1;
if (v_invert_504_ == 0)
{
lean_object* v___x_536_; 
if (v_isShared_507_ == 0)
{
v___x_536_ = v___x_506_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_gate_503_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*1, v___x_508_);
v___y_510_ = v___x_536_;
goto v___jp_509_;
}
}
else
{
uint8_t v___x_538_; lean_object* v___x_540_; 
v___x_538_ = 0;
if (v_isShared_507_ == 0)
{
v___x_540_ = v___x_506_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_gate_503_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
lean_ctor_set_uint8(v___x_540_, sizeof(void*)*1, v___x_538_);
v___y_510_ = v___x_540_;
goto v___jp_509_;
}
}
v___jp_509_:
{
uint8_t v_invert_511_; 
v_invert_511_ = lean_ctor_get_uint8(v_rhs_499_, sizeof(void*)*1);
if (v_invert_511_ == 0)
{
lean_object* v_gate_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_522_; 
v_gate_512_ = lean_ctor_get(v_rhs_499_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v_rhs_499_);
if (v_isSharedCheck_522_ == 0)
{
v___x_514_ = v_rhs_499_;
v_isShared_515_ = v_isSharedCheck_522_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_gate_512_);
lean_dec(v_rhs_499_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_522_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_gate_512_);
v___x_517_ = v_reuseFailAlloc_521_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_519_; 
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*1, v___x_508_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 1, v___x_517_);
lean_ctor_set(v___x_501_, 0, v___y_510_);
v___x_519_ = v___x_501_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___y_510_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v___x_517_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
v___y_458_ = v___x_519_;
goto v___jp_457_;
}
}
}
}
else
{
lean_object* v_gate_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_534_; 
v_gate_523_ = lean_ctor_get(v_rhs_499_, 0);
v_isSharedCheck_534_ = !lean_is_exclusive(v_rhs_499_);
if (v_isSharedCheck_534_ == 0)
{
v___x_525_ = v_rhs_499_;
v_isShared_526_ = v_isSharedCheck_534_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_gate_523_);
lean_dec(v_rhs_499_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_534_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
uint8_t v___x_527_; lean_object* v___x_529_; 
v___x_527_ = 0;
if (v_isShared_526_ == 0)
{
v___x_529_ = v___x_525_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_gate_523_);
v___x_529_ = v_reuseFailAlloc_533_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_531_; 
lean_ctor_set_uint8(v___x_529_, sizeof(void*)*1, v___x_527_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 1, v___x_529_);
lean_ctor_set(v___x_501_, 0, v___y_510_);
v___x_531_ = v___x_501_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___y_510_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v___x_529_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
v___y_458_ = v___x_531_;
goto v___jp_457_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkXorCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__4(lean_object* v_aig_544_, lean_object* v_input_545_){
_start:
{
lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v_res_575_; lean_object* v_aig_576_; lean_object* v_ref_577_; lean_object* v___y_579_; lean_object* v_lhs_604_; lean_object* v_rhs_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_644_; 
lean_inc_ref(v_input_545_);
v_res_575_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_544_, v_input_545_);
v_aig_576_ = lean_ctor_get(v_res_575_, 0);
lean_inc_ref(v_aig_576_);
v_ref_577_ = lean_ctor_get(v_res_575_, 1);
lean_inc_ref(v_ref_577_);
lean_dec_ref(v_res_575_);
v_lhs_604_ = lean_ctor_get(v_input_545_, 0);
v_rhs_605_ = lean_ctor_get(v_input_545_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v_input_545_);
if (v_isSharedCheck_644_ == 0)
{
v___x_607_ = v_input_545_;
v_isShared_608_ = v_isSharedCheck_644_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_rhs_605_);
lean_inc(v_lhs_604_);
lean_dec(v_input_545_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_644_;
goto v_resetjp_606_;
}
v___jp_546_:
{
lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_550_, 0, v___y_548_);
lean_ctor_set(v___x_550_, 1, v___y_549_);
v___x_551_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v___y_547_, v___x_550_);
return v___x_551_;
}
v___jp_552_:
{
uint8_t v_invert_556_; 
v_invert_556_ = lean_ctor_get_uint8(v___y_553_, sizeof(void*)*1);
if (v_invert_556_ == 0)
{
lean_object* v_gate_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_565_; 
v_gate_557_ = lean_ctor_get(v___y_553_, 0);
v_isSharedCheck_565_ = !lean_is_exclusive(v___y_553_);
if (v_isSharedCheck_565_ == 0)
{
v___x_559_ = v___y_553_;
v_isShared_560_ = v_isSharedCheck_565_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_gate_557_);
lean_dec(v___y_553_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_565_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
uint8_t v___x_561_; lean_object* v___x_563_; 
v___x_561_ = 1;
if (v_isShared_560_ == 0)
{
v___x_563_ = v___x_559_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_gate_557_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_ctor_set_uint8(v___x_563_, sizeof(void*)*1, v___x_561_);
v___y_547_ = v___y_554_;
v___y_548_ = v___y_555_;
v___y_549_ = v___x_563_;
goto v___jp_546_;
}
}
}
else
{
lean_object* v_gate_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_574_; 
v_gate_566_ = lean_ctor_get(v___y_553_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___y_553_);
if (v_isSharedCheck_574_ == 0)
{
v___x_568_ = v___y_553_;
v_isShared_569_ = v_isSharedCheck_574_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_gate_566_);
lean_dec(v___y_553_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_574_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
uint8_t v___x_570_; lean_object* v___x_572_; 
v___x_570_ = 0;
if (v_isShared_569_ == 0)
{
v___x_572_ = v___x_568_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_gate_566_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_ctor_set_uint8(v___x_572_, sizeof(void*)*1, v___x_570_);
v___y_547_ = v___y_554_;
v___y_548_ = v___y_555_;
v___y_549_ = v___x_572_;
goto v___jp_546_;
}
}
}
}
v___jp_578_:
{
lean_object* v_res_580_; uint8_t v_invert_581_; 
v_res_580_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_576_, v___y_579_);
v_invert_581_ = lean_ctor_get_uint8(v_ref_577_, sizeof(void*)*1);
if (v_invert_581_ == 0)
{
lean_object* v_aig_582_; lean_object* v_ref_583_; lean_object* v_gate_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_592_; 
v_aig_582_ = lean_ctor_get(v_res_580_, 0);
lean_inc_ref(v_aig_582_);
v_ref_583_ = lean_ctor_get(v_res_580_, 1);
lean_inc_ref(v_ref_583_);
lean_dec_ref(v_res_580_);
v_gate_584_ = lean_ctor_get(v_ref_577_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v_ref_577_);
if (v_isSharedCheck_592_ == 0)
{
v___x_586_ = v_ref_577_;
v_isShared_587_ = v_isSharedCheck_592_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_gate_584_);
lean_dec(v_ref_577_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_592_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
uint8_t v___x_588_; lean_object* v___x_590_; 
v___x_588_ = 1;
if (v_isShared_587_ == 0)
{
v___x_590_ = v___x_586_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_gate_584_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_ctor_set_uint8(v___x_590_, sizeof(void*)*1, v___x_588_);
v___y_553_ = v_ref_583_;
v___y_554_ = v_aig_582_;
v___y_555_ = v___x_590_;
goto v___jp_552_;
}
}
}
else
{
lean_object* v_aig_593_; lean_object* v_ref_594_; lean_object* v_gate_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_603_; 
v_aig_593_ = lean_ctor_get(v_res_580_, 0);
lean_inc_ref(v_aig_593_);
v_ref_594_ = lean_ctor_get(v_res_580_, 1);
lean_inc_ref(v_ref_594_);
lean_dec_ref(v_res_580_);
v_gate_595_ = lean_ctor_get(v_ref_577_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v_ref_577_);
if (v_isSharedCheck_603_ == 0)
{
v___x_597_ = v_ref_577_;
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_gate_595_);
lean_dec(v_ref_577_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
uint8_t v___x_599_; lean_object* v___x_601_; 
v___x_599_ = 0;
if (v_isShared_598_ == 0)
{
v___x_601_ = v___x_597_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_gate_595_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_ctor_set_uint8(v___x_601_, sizeof(void*)*1, v___x_599_);
v___y_553_ = v_ref_594_;
v___y_554_ = v_aig_593_;
v___y_555_ = v___x_601_;
goto v___jp_552_;
}
}
}
}
v_resetjp_606_:
{
lean_object* v_gate_609_; uint8_t v_invert_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_643_; 
v_gate_609_ = lean_ctor_get(v_lhs_604_, 0);
v_invert_610_ = lean_ctor_get_uint8(v_lhs_604_, sizeof(void*)*1);
v_isSharedCheck_643_ = !lean_is_exclusive(v_lhs_604_);
if (v_isSharedCheck_643_ == 0)
{
v___x_612_ = v_lhs_604_;
v_isShared_613_ = v_isSharedCheck_643_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_gate_609_);
lean_dec(v_lhs_604_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_643_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v_gate_614_; uint8_t v_invert_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_642_; 
v_gate_614_ = lean_ctor_get(v_rhs_605_, 0);
v_invert_615_ = lean_ctor_get_uint8(v_rhs_605_, sizeof(void*)*1);
v_isSharedCheck_642_ = !lean_is_exclusive(v_rhs_605_);
if (v_isSharedCheck_642_ == 0)
{
v___x_617_ = v_rhs_605_;
v_isShared_618_ = v_isSharedCheck_642_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_gate_614_);
lean_dec(v_rhs_605_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_642_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
uint8_t v___x_619_; lean_object* v___y_621_; 
v___x_619_ = 1;
if (v_invert_610_ == 0)
{
lean_object* v___x_636_; 
if (v_isShared_613_ == 0)
{
v___x_636_ = v___x_612_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_gate_609_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*1, v___x_619_);
v___y_621_ = v___x_636_;
goto v___jp_620_;
}
}
else
{
uint8_t v___x_638_; lean_object* v___x_640_; 
v___x_638_ = 0;
if (v_isShared_613_ == 0)
{
v___x_640_ = v___x_612_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_gate_609_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
lean_ctor_set_uint8(v___x_640_, sizeof(void*)*1, v___x_638_);
v___y_621_ = v___x_640_;
goto v___jp_620_;
}
}
v___jp_620_:
{
if (v_invert_615_ == 0)
{
lean_object* v___x_623_; 
if (v_isShared_618_ == 0)
{
v___x_623_ = v___x_617_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_gate_614_);
v___x_623_ = v_reuseFailAlloc_627_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_625_; 
lean_ctor_set_uint8(v___x_623_, sizeof(void*)*1, v___x_619_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 1, v___x_623_);
lean_ctor_set(v___x_607_, 0, v___y_621_);
v___x_625_ = v___x_607_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___y_621_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v___x_623_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
v___y_579_ = v___x_625_;
goto v___jp_578_;
}
}
}
else
{
uint8_t v___x_628_; lean_object* v___x_630_; 
v___x_628_ = 0;
if (v_isShared_618_ == 0)
{
v___x_630_ = v___x_617_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v_gate_614_);
v___x_630_ = v_reuseFailAlloc_634_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_632_; 
lean_ctor_set_uint8(v___x_630_, sizeof(void*)*1, v___x_628_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 1, v___x_630_);
lean_ctor_set(v___x_607_, 0, v___y_621_);
v___x_632_ = v___x_607_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___y_621_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
v___y_579_ = v___x_632_;
goto v___jp_578_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkIfCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__7(lean_object* v_aig_645_, lean_object* v_input_646_){
_start:
{
lean_object* v_discr_647_; lean_object* v_lhs_648_; lean_object* v_rhs_649_; lean_object* v___x_650_; lean_object* v_res_651_; lean_object* v_aig_652_; lean_object* v_ref_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_706_; 
v_discr_647_ = lean_ctor_get(v_input_646_, 0);
lean_inc_ref_n(v_discr_647_, 2);
v_lhs_648_ = lean_ctor_get(v_input_646_, 1);
lean_inc_ref(v_lhs_648_);
v_rhs_649_ = lean_ctor_get(v_input_646_, 2);
lean_inc_ref(v_rhs_649_);
lean_dec_ref(v_input_646_);
v___x_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_650_, 0, v_discr_647_);
lean_ctor_set(v___x_650_, 1, v_lhs_648_);
v_res_651_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_645_, v___x_650_);
v_aig_652_ = lean_ctor_get(v_res_651_, 0);
v_ref_653_ = lean_ctor_get(v_res_651_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_res_651_);
if (v_isSharedCheck_706_ == 0)
{
v___x_655_ = v_res_651_;
v_isShared_656_ = v_isSharedCheck_706_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_ref_653_);
lean_inc(v_aig_652_);
lean_dec(v_res_651_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_706_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v_gate_657_; uint8_t v_invert_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_705_; 
v_gate_657_ = lean_ctor_get(v_discr_647_, 0);
v_invert_658_ = lean_ctor_get_uint8(v_discr_647_, sizeof(void*)*1);
v_isSharedCheck_705_ = !lean_is_exclusive(v_discr_647_);
if (v_isSharedCheck_705_ == 0)
{
v___x_660_ = v_discr_647_;
v_isShared_661_ = v_isSharedCheck_705_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_gate_657_);
lean_dec(v_discr_647_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_705_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v_gate_662_; uint8_t v_invert_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_704_; 
v_gate_662_ = lean_ctor_get(v_rhs_649_, 0);
v_invert_663_ = lean_ctor_get_uint8(v_rhs_649_, sizeof(void*)*1);
v_isSharedCheck_704_ = !lean_is_exclusive(v_rhs_649_);
if (v_isSharedCheck_704_ == 0)
{
v___x_665_ = v_rhs_649_;
v_isShared_666_ = v_isSharedCheck_704_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_gate_662_);
lean_dec(v_rhs_649_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_704_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v_aig_668_; lean_object* v_ref_669_; 
if (v_invert_658_ == 0)
{
uint8_t v___x_696_; lean_object* v___x_698_; 
v___x_696_ = 1;
if (v_isShared_661_ == 0)
{
v___x_698_ = v___x_660_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_gate_657_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_ctor_set_uint8(v___x_698_, sizeof(void*)*1, v___x_696_);
v_aig_668_ = v_aig_652_;
v_ref_669_ = v___x_698_;
goto v___jp_667_;
}
}
else
{
uint8_t v___x_700_; lean_object* v___x_702_; 
v___x_700_ = 0;
if (v_isShared_661_ == 0)
{
v___x_702_ = v___x_660_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_gate_657_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*1, v___x_700_);
v_aig_668_ = v_aig_652_;
v_ref_669_ = v___x_702_;
goto v___jp_667_;
}
}
v___jp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_666_ == 0)
{
v___x_671_ = v___x_665_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_gate_662_);
lean_ctor_set_uint8(v_reuseFailAlloc_695_, sizeof(void*)*1, v_invert_663_);
v___x_671_ = v_reuseFailAlloc_695_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_673_; 
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v___x_671_);
lean_ctor_set(v___x_655_, 0, v_ref_669_);
v___x_673_ = v___x_655_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_ref_669_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___x_671_);
v___x_673_ = v_reuseFailAlloc_694_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v_res_674_; lean_object* v_aig_675_; lean_object* v_ref_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_693_; 
v_res_674_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_668_, v___x_673_);
v_aig_675_ = lean_ctor_get(v_res_674_, 0);
v_ref_676_ = lean_ctor_get(v_res_674_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v_res_674_);
if (v_isSharedCheck_693_ == 0)
{
v___x_678_ = v_res_674_;
v_isShared_679_ = v_isSharedCheck_693_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_ref_676_);
lean_inc(v_aig_675_);
lean_dec(v_res_674_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_693_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v_gate_680_; uint8_t v_invert_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_692_; 
v_gate_680_ = lean_ctor_get(v_ref_653_, 0);
v_invert_681_ = lean_ctor_get_uint8(v_ref_653_, sizeof(void*)*1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_ref_653_);
if (v_isSharedCheck_692_ == 0)
{
v___x_683_ = v_ref_653_;
v_isShared_684_ = v_isSharedCheck_692_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_gate_680_);
lean_dec(v_ref_653_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_692_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v_lhsRef_686_; 
if (v_isShared_684_ == 0)
{
v_lhsRef_686_ = v___x_683_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_gate_680_);
lean_ctor_set_uint8(v_reuseFailAlloc_691_, sizeof(void*)*1, v_invert_681_);
v_lhsRef_686_ = v_reuseFailAlloc_691_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_688_; 
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 0, v_lhsRef_686_);
v___x_688_ = v___x_678_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_lhsRef_686_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_ref_676_);
v___x_688_ = v_reuseFailAlloc_690_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_689_; 
v___x_689_ = l_Std_Internal_Sat_AIG_mkOrCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__6(v_aig_675_, v___x_688_);
return v___x_689_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_mkBEqCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__5(lean_object* v_aig_707_, lean_object* v_input_708_){
_start:
{
lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v_lhs_715_; lean_object* v_rhs_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_829_; 
v_lhs_715_ = lean_ctor_get(v_input_708_, 0);
v_rhs_716_ = lean_ctor_get(v_input_708_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_input_708_);
if (v_isSharedCheck_829_ == 0)
{
v___x_718_ = v_input_708_;
v_isShared_719_ = v_isSharedCheck_829_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_rhs_716_);
lean_inc(v_lhs_715_);
lean_dec(v_input_708_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_829_;
goto v_resetjp_717_;
}
v___jp_709_:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___y_711_);
lean_ctor_set(v___x_713_, 1, v___y_712_);
v___x_714_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v___y_710_, v___x_713_);
return v___x_714_;
}
v_resetjp_717_:
{
lean_object* v_gate_720_; uint8_t v_invert_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_828_; 
v_gate_720_ = lean_ctor_get(v_lhs_715_, 0);
v_invert_721_ = lean_ctor_get_uint8(v_lhs_715_, sizeof(void*)*1);
v_isSharedCheck_828_ = !lean_is_exclusive(v_lhs_715_);
if (v_isSharedCheck_828_ == 0)
{
v___x_723_ = v_lhs_715_;
v_isShared_724_ = v_isSharedCheck_828_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_gate_720_);
lean_dec(v_lhs_715_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_828_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
uint8_t v___x_725_; uint8_t v___x_726_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_775_; lean_object* v___y_776_; uint8_t v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___y_793_; lean_object* v___y_818_; 
v___x_725_ = 0;
v___x_726_ = 1;
if (v_invert_721_ == 0)
{
lean_object* v___x_826_; 
lean_inc(v_gate_720_);
v___x_826_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_826_, 0, v_gate_720_);
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*1, v___x_725_);
v___y_818_ = v___x_826_;
goto v___jp_817_;
}
else
{
lean_object* v___x_827_; 
lean_inc(v_gate_720_);
v___x_827_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_827_, 0, v_gate_720_);
lean_ctor_set_uint8(v___x_827_, sizeof(void*)*1, v___x_726_);
v___y_818_ = v___x_827_;
goto v___jp_817_;
}
v___jp_727_:
{
uint8_t v_invert_731_; 
v_invert_731_ = lean_ctor_get_uint8(v___y_729_, sizeof(void*)*1);
if (v_invert_731_ == 0)
{
lean_object* v_gate_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_739_; 
v_gate_732_ = lean_ctor_get(v___y_729_, 0);
v_isSharedCheck_739_ = !lean_is_exclusive(v___y_729_);
if (v_isSharedCheck_739_ == 0)
{
v___x_734_ = v___y_729_;
v_isShared_735_ = v_isSharedCheck_739_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_gate_732_);
lean_dec(v___y_729_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_739_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___x_737_; 
if (v_isShared_735_ == 0)
{
v___x_737_ = v___x_734_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_gate_732_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
lean_ctor_set_uint8(v___x_737_, sizeof(void*)*1, v___x_726_);
v___y_710_ = v___y_728_;
v___y_711_ = v___y_730_;
v___y_712_ = v___x_737_;
goto v___jp_709_;
}
}
}
else
{
lean_object* v_gate_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_747_; 
v_gate_740_ = lean_ctor_get(v___y_729_, 0);
v_isSharedCheck_747_ = !lean_is_exclusive(v___y_729_);
if (v_isSharedCheck_747_ == 0)
{
v___x_742_ = v___y_729_;
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_gate_740_);
lean_dec(v___y_729_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_gate_740_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*1, v___x_725_);
v___y_710_ = v___y_728_;
v___y_711_ = v___y_730_;
v___y_712_ = v___x_745_;
goto v___jp_709_;
}
}
}
}
v___jp_748_:
{
lean_object* v_res_752_; uint8_t v_invert_753_; 
v_res_752_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v___y_749_, v___y_751_);
v_invert_753_ = lean_ctor_get_uint8(v___y_750_, sizeof(void*)*1);
if (v_invert_753_ == 0)
{
lean_object* v_aig_754_; lean_object* v_ref_755_; lean_object* v_gate_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
v_aig_754_ = lean_ctor_get(v_res_752_, 0);
lean_inc_ref(v_aig_754_);
v_ref_755_ = lean_ctor_get(v_res_752_, 1);
lean_inc_ref(v_ref_755_);
lean_dec_ref(v_res_752_);
v_gate_756_ = lean_ctor_get(v___y_750_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___y_750_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___y_750_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_gate_756_);
lean_dec(v___y_750_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_gate_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*1, v___x_726_);
v___y_728_ = v_aig_754_;
v___y_729_ = v_ref_755_;
v___y_730_ = v___x_761_;
goto v___jp_727_;
}
}
}
else
{
lean_object* v_aig_764_; lean_object* v_ref_765_; lean_object* v_gate_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_773_; 
v_aig_764_ = lean_ctor_get(v_res_752_, 0);
lean_inc_ref(v_aig_764_);
v_ref_765_ = lean_ctor_get(v_res_752_, 1);
lean_inc_ref(v_ref_765_);
lean_dec_ref(v_res_752_);
v_gate_766_ = lean_ctor_get(v___y_750_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___y_750_);
if (v_isSharedCheck_773_ == 0)
{
v___x_768_ = v___y_750_;
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_gate_766_);
lean_dec(v___y_750_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_771_; 
if (v_isShared_769_ == 0)
{
v___x_771_ = v___x_768_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_gate_766_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*1, v___x_725_);
v___y_728_ = v_aig_764_;
v___y_729_ = v_ref_765_;
v___y_730_ = v___x_771_;
goto v___jp_727_;
}
}
}
}
v___jp_774_:
{
if (v___y_777_ == 0)
{
lean_object* v___x_781_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___y_778_);
v___x_781_ = v___x_723_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v___y_778_);
v___x_781_ = v_reuseFailAlloc_785_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_783_; 
lean_ctor_set_uint8(v___x_781_, sizeof(void*)*1, v___x_725_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v___x_781_);
lean_ctor_set(v___x_718_, 0, v___y_779_);
v___x_783_ = v___x_718_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___y_779_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_781_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
v___y_749_ = v___y_775_;
v___y_750_ = v___y_776_;
v___y_751_ = v___x_783_;
goto v___jp_748_;
}
}
}
else
{
lean_object* v___x_787_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___y_778_);
v___x_787_ = v___x_723_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___y_778_);
v___x_787_ = v_reuseFailAlloc_791_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_789_; 
lean_ctor_set_uint8(v___x_787_, sizeof(void*)*1, v___x_726_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v___x_787_);
lean_ctor_set(v___x_718_, 0, v___y_779_);
v___x_789_ = v___x_718_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___y_779_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v___x_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
v___y_749_ = v___y_775_;
v___y_750_ = v___y_776_;
v___y_751_ = v___x_789_;
goto v___jp_748_;
}
}
}
}
v___jp_792_:
{
lean_object* v_res_794_; 
v_res_794_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_707_, v___y_793_);
if (v_invert_721_ == 0)
{
lean_object* v_aig_795_; lean_object* v_ref_796_; lean_object* v_gate_797_; uint8_t v_invert_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_805_; 
v_aig_795_ = lean_ctor_get(v_res_794_, 0);
lean_inc_ref(v_aig_795_);
v_ref_796_ = lean_ctor_get(v_res_794_, 1);
lean_inc_ref(v_ref_796_);
lean_dec_ref(v_res_794_);
v_gate_797_ = lean_ctor_get(v_rhs_716_, 0);
v_invert_798_ = lean_ctor_get_uint8(v_rhs_716_, sizeof(void*)*1);
v_isSharedCheck_805_ = !lean_is_exclusive(v_rhs_716_);
if (v_isSharedCheck_805_ == 0)
{
v___x_800_ = v_rhs_716_;
v_isShared_801_ = v_isSharedCheck_805_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_gate_797_);
lean_dec(v_rhs_716_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_805_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_803_; 
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 0, v_gate_720_);
v___x_803_ = v___x_800_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_gate_720_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_ctor_set_uint8(v___x_803_, sizeof(void*)*1, v___x_726_);
v___y_775_ = v_aig_795_;
v___y_776_ = v_ref_796_;
v___y_777_ = v_invert_798_;
v___y_778_ = v_gate_797_;
v___y_779_ = v___x_803_;
goto v___jp_774_;
}
}
}
else
{
lean_object* v_aig_806_; lean_object* v_ref_807_; lean_object* v_gate_808_; uint8_t v_invert_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_816_; 
v_aig_806_ = lean_ctor_get(v_res_794_, 0);
lean_inc_ref(v_aig_806_);
v_ref_807_ = lean_ctor_get(v_res_794_, 1);
lean_inc_ref(v_ref_807_);
lean_dec_ref(v_res_794_);
v_gate_808_ = lean_ctor_get(v_rhs_716_, 0);
v_invert_809_ = lean_ctor_get_uint8(v_rhs_716_, sizeof(void*)*1);
v_isSharedCheck_816_ = !lean_is_exclusive(v_rhs_716_);
if (v_isSharedCheck_816_ == 0)
{
v___x_811_ = v_rhs_716_;
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_gate_808_);
lean_dec(v_rhs_716_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v_gate_720_);
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_gate_720_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_ctor_set_uint8(v___x_814_, sizeof(void*)*1, v___x_725_);
v___y_775_ = v_aig_806_;
v___y_776_ = v_ref_807_;
v___y_777_ = v_invert_809_;
v___y_778_ = v_gate_808_;
v___y_779_ = v___x_814_;
goto v___jp_774_;
}
}
}
}
v___jp_817_:
{
uint8_t v_invert_819_; 
v_invert_819_ = lean_ctor_get_uint8(v_rhs_716_, sizeof(void*)*1);
if (v_invert_819_ == 0)
{
lean_object* v_gate_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v_gate_820_ = lean_ctor_get(v_rhs_716_, 0);
lean_inc(v_gate_820_);
v___x_821_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_821_, 0, v_gate_820_);
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*1, v___x_726_);
v___x_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_822_, 0, v___y_818_);
lean_ctor_set(v___x_822_, 1, v___x_821_);
v___y_793_ = v___x_822_;
goto v___jp_792_;
}
else
{
lean_object* v_gate_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v_gate_823_ = lean_ctor_get(v_rhs_716_, 0);
lean_inc(v_gate_823_);
v___x_824_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_824_, 0, v_gate_823_);
lean_ctor_set_uint8(v___x_824_, sizeof(void*)*1, v___x_725_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___y_818_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___y_793_ = v___x_825_;
goto v___jp_792_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11___redArg(lean_object* v_x_830_, lean_object* v_x_831_){
_start:
{
if (!lean_is_scalar(v_x_831_))
{
lean_object* v_key_832_; lean_object* v_value_833_; lean_object* v_tail_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_862_; 
v_key_832_ = lean_ctor_get(v_x_831_, 0);
v_value_833_ = lean_ctor_get(v_x_831_, 1);
v_tail_834_ = lean_ctor_get(v_x_831_, 2);
v_isSharedCheck_862_ = !lean_is_exclusive(v_x_831_);
if (v_isSharedCheck_862_ == 0)
{
v___x_836_ = v_x_831_;
v_isShared_837_ = v_isSharedCheck_862_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_tail_834_);
lean_inc(v_value_833_);
lean_inc(v_key_832_);
lean_dec(v_x_831_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_862_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; uint64_t v___y_840_; 
v___x_838_ = lean_array_get_size(v_x_830_);
switch(lean_obj_tag(v_key_832_))
{
case 1:
{
uint64_t v_hashCode_858_; 
v_hashCode_858_ = lean_ctor_get_uint64(v_key_832_, 0);
v___y_840_ = v_hashCode_858_;
goto v___jp_839_;
}
case 3:
{
uint64_t v_hashCode_859_; 
v_hashCode_859_ = lean_ctor_get_uint64(v_key_832_, sizeof(void*)*2);
v___y_840_ = v_hashCode_859_;
goto v___jp_839_;
}
case 4:
{
uint64_t v_hashCode_860_; 
v_hashCode_860_ = lean_ctor_get_uint64(v_key_832_, sizeof(void*)*3);
v___y_840_ = v_hashCode_860_;
goto v___jp_839_;
}
default: 
{
uint64_t v_hashCode_861_; 
v_hashCode_861_ = lean_ctor_get_uint64(v_key_832_, sizeof(void*)*1);
v___y_840_ = v_hashCode_861_;
goto v___jp_839_;
}
}
v___jp_839_:
{
uint64_t v___x_841_; uint64_t v___x_842_; uint64_t v_fold_843_; uint64_t v___x_844_; uint64_t v___x_845_; uint64_t v___x_846_; size_t v___x_847_; size_t v___x_848_; size_t v___x_849_; size_t v___x_850_; size_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_841_ = 32ULL;
v___x_842_ = lean_uint64_shift_right(v___y_840_, v___x_841_);
v_fold_843_ = lean_uint64_xor(v___y_840_, v___x_842_);
v___x_844_ = 16ULL;
v___x_845_ = lean_uint64_shift_right(v_fold_843_, v___x_844_);
v___x_846_ = lean_uint64_xor(v_fold_843_, v___x_845_);
v___x_847_ = lean_uint64_to_usize(v___x_846_);
v___x_848_ = lean_usize_of_nat(v___x_838_);
v___x_849_ = ((size_t)1ULL);
v___x_850_ = lean_usize_sub(v___x_848_, v___x_849_);
v___x_851_ = lean_usize_land(v___x_847_, v___x_850_);
v___x_852_ = lean_array_uget_borrowed(v_x_830_, v___x_851_);
lean_inc(v___x_852_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 2, v___x_852_);
v___x_854_ = v___x_836_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_key_832_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_value_833_);
lean_ctor_set(v_reuseFailAlloc_857_, 2, v___x_852_);
v___x_854_ = v_reuseFailAlloc_857_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_855_; 
v___x_855_ = lean_array_uset(v_x_830_, v___x_851_, v___x_854_);
v_x_830_ = v___x_855_;
v_x_831_ = v_tail_834_;
goto _start;
}
}
}
}
else
{
return v_x_830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5___redArg(lean_object* v_i_863_, lean_object* v_source_864_, lean_object* v_target_865_){
_start:
{
lean_object* v___x_866_; uint8_t v___x_867_; 
v___x_866_ = lean_array_get_size(v_source_864_);
v___x_867_ = lean_nat_dec_lt(v_i_863_, v___x_866_);
if (v___x_867_ == 0)
{
lean_dec_ref(v_source_864_);
lean_dec(v_i_863_);
return v_target_865_;
}
else
{
lean_object* v_xs_868_; lean_object* v_es_869_; lean_object* v___x_870_; lean_object* v_source_871_; lean_object* v_target_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v_xs_868_ = lean_ensure_exclusive_array(v_source_864_);
v_es_869_ = lean_array_fget_borrowed(v_xs_868_, v_i_863_);
v___x_870_ = lean_box(0);
v_source_871_ = lean_array_fset_exclusive_no_dec(v_xs_868_, v_i_863_, v___x_870_);
v_target_872_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11___redArg(v_target_865_, v_es_869_);
v___x_873_ = lean_unsigned_to_nat(1u);
v___x_874_ = lean_nat_add(v_i_863_, v___x_873_);
lean_dec(v_i_863_);
v_i_863_ = v___x_874_;
v_source_864_ = v_source_871_;
v_target_865_ = v_target_872_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3___redArg(lean_object* v_data_876_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v_nbuckets_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_877_ = lean_array_get_size(v_data_876_);
v___x_878_ = lean_unsigned_to_nat(2u);
v_nbuckets_879_ = lean_nat_mul(v___x_877_, v___x_878_);
v___x_880_ = lean_unsigned_to_nat(0u);
v___x_881_ = lean_box(0);
v___x_882_ = lean_mk_array(v_nbuckets_879_, v___x_881_);
v___x_883_ = lean_array_propagate_mark(v_data_876_, v___x_882_);
v___x_884_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5___redArg(v___x_880_, v_data_876_, v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4___redArg(lean_object* v_a_885_, lean_object* v_b_886_, lean_object* v_x_887_){
_start:
{
if (!lean_is_scalar(v_x_887_))
{
lean_object* v_key_888_; lean_object* v_value_889_; lean_object* v_tail_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_902_; 
v_key_888_ = lean_ctor_get(v_x_887_, 0);
v_value_889_ = lean_ctor_get(v_x_887_, 1);
v_tail_890_ = lean_ctor_get(v_x_887_, 2);
v_isSharedCheck_902_ = !lean_is_exclusive(v_x_887_);
if (v_isSharedCheck_902_ == 0)
{
v___x_892_ = v_x_887_;
v_isShared_893_ = v_isSharedCheck_902_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_tail_890_);
lean_inc(v_value_889_);
lean_inc(v_key_888_);
lean_dec(v_x_887_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_902_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
uint8_t v___x_894_; 
v___x_894_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_key_888_, v_a_885_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4___redArg(v_a_885_, v_b_886_, v_tail_890_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 2, v___x_895_);
v___x_897_ = v___x_892_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_key_888_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v_value_889_);
lean_ctor_set(v_reuseFailAlloc_898_, 2, v___x_895_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
else
{
lean_object* v___x_900_; 
lean_dec(v_value_889_);
lean_dec(v_key_888_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 1, v_b_886_);
lean_ctor_set(v___x_892_, 0, v_a_885_);
v___x_900_ = v___x_892_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_885_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_b_886_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v_tail_890_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
else
{
lean_dec(v_b_886_);
lean_dec_ref(v_a_885_);
return v_x_887_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg(lean_object* v_a_903_, lean_object* v_x_904_){
_start:
{
if (!lean_is_scalar(v_x_904_))
{
lean_object* v_key_906_; lean_object* v_tail_907_; uint8_t v___x_908_; 
v_key_906_ = lean_ctor_get(v_x_904_, 0);
v_tail_907_ = lean_ctor_get(v_x_904_, 2);
v___x_908_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_key_906_, v_a_903_);
if (v___x_908_ == 0)
{
v_x_904_ = v_tail_907_;
goto _start;
}
else
{
return v___x_908_;
}
}
else
{
uint8_t v___x_905_; 
v___x_905_ = 0;
return v___x_905_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg___boxed(lean_object* v_a_910_, lean_object* v_x_911_){
_start:
{
uint8_t v_res_912_; lean_object* v_r_913_; 
v_res_912_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg(v_a_910_, v_x_911_);
lean_dec(v_x_911_);
lean_dec_ref(v_a_910_);
v_r_913_ = lean_box(v_res_912_);
return v_r_913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1___redArg(lean_object* v_m_914_, lean_object* v_a_915_, lean_object* v_b_916_){
_start:
{
lean_object* v_size_917_; lean_object* v_buckets_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_966_; 
v_size_917_ = lean_ctor_get(v_m_914_, 0);
v_buckets_918_ = lean_ctor_get(v_m_914_, 1);
v_isSharedCheck_966_ = !lean_is_exclusive(v_m_914_);
if (v_isSharedCheck_966_ == 0)
{
v___x_920_ = v_m_914_;
v_isShared_921_ = v_isSharedCheck_966_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_buckets_918_);
lean_inc(v_size_917_);
lean_dec(v_m_914_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_966_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; uint64_t v___y_924_; 
v___x_922_ = lean_array_get_size(v_buckets_918_);
switch(lean_ptr_tag(v_a_915_))
{
case 1:
{
uint64_t v_hashCode_962_; 
v_hashCode_962_ = lean_ctor_get_uint64(v_a_915_, 0);
v___y_924_ = v_hashCode_962_;
goto v___jp_923_;
}
case 3:
{
uint64_t v_hashCode_963_; 
v_hashCode_963_ = lean_ctor_get_uint64(v_a_915_, sizeof(void*)*2);
v___y_924_ = v_hashCode_963_;
goto v___jp_923_;
}
case 4:
{
uint64_t v_hashCode_964_; 
v_hashCode_964_ = lean_ctor_get_uint64(v_a_915_, sizeof(void*)*3);
v___y_924_ = v_hashCode_964_;
goto v___jp_923_;
}
default: 
{
uint64_t v_hashCode_965_; 
v_hashCode_965_ = lean_ctor_get_uint64(v_a_915_, sizeof(void*)*1);
v___y_924_ = v_hashCode_965_;
goto v___jp_923_;
}
}
v___jp_923_:
{
uint64_t v___x_925_; uint64_t v___x_926_; uint64_t v_fold_927_; uint64_t v___x_928_; uint64_t v___x_929_; uint64_t v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v___x_933_; size_t v___x_934_; size_t v___x_935_; lean_object* v_bkt_936_; uint8_t v___x_937_; 
v___x_925_ = 32ULL;
v___x_926_ = lean_uint64_shift_right(v___y_924_, v___x_925_);
v_fold_927_ = lean_uint64_xor(v___y_924_, v___x_926_);
v___x_928_ = 16ULL;
v___x_929_ = lean_uint64_shift_right(v_fold_927_, v___x_928_);
v___x_930_ = lean_uint64_xor(v_fold_927_, v___x_929_);
v___x_931_ = lean_uint64_to_usize(v___x_930_);
v___x_932_ = lean_usize_of_nat(v___x_922_);
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_sub(v___x_932_, v___x_933_);
v___x_935_ = lean_usize_land(v___x_931_, v___x_934_);
v_bkt_936_ = lean_array_uget_borrowed(v_buckets_918_, v___x_935_);
v___x_937_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg(v_a_915_, v_bkt_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; lean_object* v_size_x27_939_; lean_object* v___x_940_; lean_object* v_buckets_x27_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v___x_938_ = lean_unsigned_to_nat(1u);
v_size_x27_939_ = lean_nat_add(v_size_917_, v___x_938_);
lean_dec(v_size_917_);
lean_inc(v_bkt_936_);
v___x_940_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_940_, 0, v_a_915_);
lean_ctor_set(v___x_940_, 1, v_b_916_);
lean_ctor_set(v___x_940_, 2, v_bkt_936_);
v_buckets_x27_941_ = lean_array_uset(v_buckets_918_, v___x_935_, v___x_940_);
v___x_942_ = lean_unsigned_to_nat(4u);
v___x_943_ = lean_nat_mul(v_size_x27_939_, v___x_942_);
v___x_944_ = lean_unsigned_to_nat(3u);
v___x_945_ = lean_nat_div(v___x_943_, v___x_944_);
lean_dec(v___x_943_);
v___x_946_ = lean_array_get_size(v_buckets_x27_941_);
v___x_947_ = lean_nat_dec_le(v___x_945_, v___x_946_);
lean_dec(v___x_945_);
if (v___x_947_ == 0)
{
lean_object* v_val_948_; lean_object* v___x_950_; 
v_val_948_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3___redArg(v_buckets_x27_941_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v_val_948_);
lean_ctor_set(v___x_920_, 0, v_size_x27_939_);
v___x_950_ = v___x_920_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_size_x27_939_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v_val_948_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
else
{
lean_object* v___x_953_; 
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v_buckets_x27_941_);
lean_ctor_set(v___x_920_, 0, v_size_x27_939_);
v___x_953_ = v___x_920_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_size_x27_939_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v_buckets_x27_941_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
else
{
lean_object* v___x_955_; lean_object* v_buckets_x27_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_960_; 
lean_inc(v_bkt_936_);
v___x_955_ = lean_box(0);
v_buckets_x27_956_ = lean_array_uset(v_buckets_918_, v___x_935_, v___x_955_);
v___x_957_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4___redArg(v_a_915_, v_b_916_, v_bkt_936_);
v___x_958_ = lean_array_uset(v_buckets_x27_956_, v___x_935_, v___x_957_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_958_);
v___x_960_ = v___x_920_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_size_917_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v___x_958_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
return v___x_960_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg(lean_object* v_a_967_, lean_object* v_x_968_){
_start:
{
if (!lean_is_scalar(v_x_968_))
{
lean_object* v_key_970_; lean_object* v_value_971_; lean_object* v_tail_972_; uint8_t v___x_973_; 
v_key_970_ = lean_ctor_get(v_x_968_, 0);
v_value_971_ = lean_ctor_get(v_x_968_, 1);
v_tail_972_ = lean_ctor_get(v_x_968_, 2);
v___x_973_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_key_970_, v_a_967_);
if (v___x_973_ == 0)
{
v_x_968_ = v_tail_972_;
goto _start;
}
else
{
lean_object* v___x_975_; 
lean_inc(v_value_971_);
v___x_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_975_, 0, v_value_971_);
return v___x_975_;
}
}
else
{
lean_object* v___x_969_; 
v___x_969_ = lean_box(0);
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg___boxed(lean_object* v_a_976_, lean_object* v_x_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg(v_a_976_, v_x_977_);
lean_dec(v_x_977_);
lean_dec_ref(v_a_976_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg(lean_object* v_m_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_buckets_981_; lean_object* v___x_982_; uint64_t v___y_984_; 
v_buckets_981_ = lean_ctor_get(v_m_979_, 1);
v___x_982_ = lean_array_get_size(v_buckets_981_);
switch(lean_ptr_tag(v_a_980_))
{
case 1:
{
uint64_t v_hashCode_998_; 
v_hashCode_998_ = lean_ctor_get_uint64(v_a_980_, 0);
v___y_984_ = v_hashCode_998_;
goto v___jp_983_;
}
case 3:
{
uint64_t v_hashCode_999_; 
v_hashCode_999_ = lean_ctor_get_uint64(v_a_980_, sizeof(void*)*2);
v___y_984_ = v_hashCode_999_;
goto v___jp_983_;
}
case 4:
{
uint64_t v_hashCode_1000_; 
v_hashCode_1000_ = lean_ctor_get_uint64(v_a_980_, sizeof(void*)*3);
v___y_984_ = v_hashCode_1000_;
goto v___jp_983_;
}
default: 
{
uint64_t v_hashCode_1001_; 
v_hashCode_1001_ = lean_ctor_get_uint64(v_a_980_, sizeof(void*)*1);
v___y_984_ = v_hashCode_1001_;
goto v___jp_983_;
}
}
v___jp_983_:
{
uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v_fold_987_; uint64_t v___x_988_; uint64_t v___x_989_; uint64_t v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; size_t v___x_994_; size_t v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_985_ = 32ULL;
v___x_986_ = lean_uint64_shift_right(v___y_984_, v___x_985_);
v_fold_987_ = lean_uint64_xor(v___y_984_, v___x_986_);
v___x_988_ = 16ULL;
v___x_989_ = lean_uint64_shift_right(v_fold_987_, v___x_988_);
v___x_990_ = lean_uint64_xor(v_fold_987_, v___x_989_);
v___x_991_ = lean_uint64_to_usize(v___x_990_);
v___x_992_ = lean_usize_of_nat(v___x_982_);
v___x_993_ = ((size_t)1ULL);
v___x_994_ = lean_usize_sub(v___x_992_, v___x_993_);
v___x_995_ = lean_usize_land(v___x_991_, v___x_994_);
v___x_996_ = lean_array_uget_borrowed(v_buckets_981_, v___x_995_);
v___x_997_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg(v_a_980_, v___x_996_);
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg___boxed(lean_object* v_m_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg(v_m_1002_, v_a_1003_);
lean_dec_ref(v_a_1003_);
lean_dec_ref(v_m_1002_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go(lean_object* v_aig_1005_, lean_object* v_expr_1006_, lean_object* v_cache_1007_){
_start:
{
switch(lean_ptr_tag(v_expr_1006_))
{
case 0:
{
lean_object* v_a_1008_; lean_object* v_exprs_1009_; lean_object* v_map_1010_; lean_object* v___x_1012_; uint8_t v_isShared_1013_; uint8_t v_isSharedCheck_1037_; 
v_a_1008_ = lean_ctor_get(v_expr_1006_, 0);
lean_inc_ref(v_a_1008_);
lean_dec_ref_known(v_expr_1006_, 1);
v_exprs_1009_ = lean_ctor_get(v_cache_1007_, 0);
v_map_1010_ = lean_ctor_get(v_cache_1007_, 1);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_cache_1007_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1012_ = v_cache_1007_;
v_isShared_1013_ = v_isSharedCheck_1037_;
goto v_resetjp_1011_;
}
else
{
lean_inc(v_map_1010_);
lean_inc(v_exprs_1009_);
lean_dec(v_cache_1007_);
v___x_1012_ = lean_box(0);
v_isShared_1013_ = v_isSharedCheck_1037_;
goto v_resetjp_1011_;
}
v_resetjp_1011_:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v_result_1016_; lean_object* v_cache_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1036_; 
v___x_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1014_, 0, v_a_1008_);
lean_ctor_set(v___x_1014_, 1, v_exprs_1009_);
v___x_1015_ = l_Std_Tactic_BVDecide_BVPred_bitblast(v_aig_1005_, v___x_1014_);
v_result_1016_ = lean_ctor_get(v___x_1015_, 0);
v_cache_1017_ = lean_ctor_get(v___x_1015_, 1);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1019_ = v___x_1015_;
v_isShared_1020_ = v_isSharedCheck_1036_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_cache_1017_);
lean_inc(v_result_1016_);
lean_dec(v___x_1015_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1036_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v_aig_1021_; lean_object* v_ref_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1035_; 
v_aig_1021_ = lean_ctor_get(v_result_1016_, 0);
v_ref_1022_ = lean_ctor_get(v_result_1016_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_result_1016_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1024_ = v_result_1016_;
v_isShared_1025_ = v_isSharedCheck_1035_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_ref_1022_);
lean_inc(v_aig_1021_);
lean_dec(v_result_1016_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1035_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_aig_1021_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v_ref_1022_);
v___x_1027_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
lean_object* v___x_1029_; 
if (v_isShared_1013_ == 0)
{
lean_ctor_set(v___x_1012_, 0, v_cache_1017_);
v___x_1029_ = v___x_1012_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_cache_1017_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_map_1010_);
v___x_1029_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___x_1031_; 
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 1, v___x_1029_);
lean_ctor_set(v___x_1019_, 0, v___x_1027_);
v___x_1031_ = v___x_1019_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_1027_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v___x_1029_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
}
}
}
}
case 1:
{
uint8_t v_a_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v_a_1038_ = lean_ctor_get_uint8(v_expr_1006_, 8);
lean_dec_ref_known(v_expr_1006_, 0);
v___x_1039_ = lean_unsigned_to_nat(0u);
v___x_1040_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*1, v_a_1038_);
v___x_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1041_, 0, v_aig_1005_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1041_);
lean_ctor_set(v___x_1042_, 1, v_cache_1007_);
return v___x_1042_;
}
case 2:
{
lean_object* v_a_1043_; lean_object* v___x_1044_; lean_object* v_result_1045_; lean_object* v_cache_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1102_; 
v_a_1043_ = lean_ctor_get(v_expr_1006_, 0);
lean_inc_ref(v_a_1043_);
lean_dec_ref_known(v_expr_1006_, 1);
v___x_1044_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1005_, v_a_1043_, v_cache_1007_);
v_result_1045_ = lean_ctor_get(v___x_1044_, 0);
v_cache_1046_ = lean_ctor_get(v___x_1044_, 1);
v_isSharedCheck_1102_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1048_ = v___x_1044_;
v_isShared_1049_ = v_isSharedCheck_1102_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_cache_1046_);
lean_inc(v_result_1045_);
lean_dec(v___x_1044_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1102_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___y_1051_; lean_object* v_ref_1064_; uint8_t v_invert_1065_; 
v_ref_1064_ = lean_ctor_get(v_result_1045_, 1);
lean_inc_ref(v_ref_1064_);
v_invert_1065_ = lean_ctor_get_uint8(v_ref_1064_, sizeof(void*)*1);
if (v_invert_1065_ == 0)
{
lean_object* v_aig_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1082_; 
v_aig_1066_ = lean_ctor_get(v_result_1045_, 0);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_result_1045_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v_result_1045_, 1);
lean_dec(v_unused_1083_);
v___x_1068_ = v_result_1045_;
v_isShared_1069_ = v_isSharedCheck_1082_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_aig_1066_);
lean_dec(v_result_1045_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1082_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v_gate_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1081_; 
v_gate_1070_ = lean_ctor_get(v_ref_1064_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_ref_1064_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1072_ = v_ref_1064_;
v_isShared_1073_ = v_isSharedCheck_1081_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_gate_1070_);
lean_dec(v_ref_1064_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1081_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
uint8_t v___x_1074_; lean_object* v___x_1076_; 
v___x_1074_ = 1;
if (v_isShared_1073_ == 0)
{
v___x_1076_ = v___x_1072_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_gate_1070_);
v___x_1076_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1078_; 
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1, v___x_1074_);
if (v_isShared_1069_ == 0)
{
lean_ctor_set(v___x_1068_, 1, v___x_1076_);
v___x_1078_ = v___x_1068_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_aig_1066_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v___x_1076_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
v___y_1051_ = v___x_1078_;
goto v___jp_1050_;
}
}
}
}
}
else
{
lean_object* v_aig_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1100_; 
v_aig_1084_ = lean_ctor_get(v_result_1045_, 0);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_result_1045_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v_result_1045_, 1);
lean_dec(v_unused_1101_);
v___x_1086_ = v_result_1045_;
v_isShared_1087_ = v_isSharedCheck_1100_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_aig_1084_);
lean_dec(v_result_1045_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1100_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
lean_object* v_gate_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1099_; 
v_gate_1088_ = lean_ctor_get(v_ref_1064_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_ref_1064_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1090_ = v_ref_1064_;
v_isShared_1091_ = v_isSharedCheck_1099_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_gate_1088_);
lean_dec(v_ref_1064_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1099_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
uint8_t v___x_1092_; lean_object* v___x_1094_; 
v___x_1092_ = 0;
if (v_isShared_1091_ == 0)
{
v___x_1094_ = v___x_1090_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v_gate_1088_);
v___x_1094_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
lean_object* v___x_1096_; 
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*1, v___x_1092_);
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 1, v___x_1094_);
v___x_1096_ = v___x_1086_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_aig_1084_);
lean_ctor_set(v_reuseFailAlloc_1097_, 1, v___x_1094_);
v___x_1096_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
v___y_1051_ = v___x_1096_;
goto v___jp_1050_;
}
}
}
}
}
v___jp_1050_:
{
lean_object* v_exprs_1052_; lean_object* v_map_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1063_; 
v_exprs_1052_ = lean_ctor_get(v_cache_1046_, 0);
v_map_1053_ = lean_ctor_get(v_cache_1046_, 1);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_cache_1046_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1055_ = v_cache_1046_;
v_isShared_1056_ = v_isSharedCheck_1063_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_map_1053_);
lean_inc(v_exprs_1052_);
lean_dec(v_cache_1046_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1063_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v_cache_1058_; 
if (v_isShared_1056_ == 0)
{
v_cache_1058_ = v___x_1055_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_exprs_1052_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_map_1053_);
v_cache_1058_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1060_; 
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v_cache_1058_);
lean_ctor_set(v___x_1048_, 0, v___y_1051_);
v___x_1060_ = v___x_1048_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___y_1051_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_cache_1058_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
}
}
}
case 3:
{
uint8_t v_a_1103_; lean_object* v_a_1104_; lean_object* v_a_1105_; lean_object* v___x_1106_; lean_object* v_result_1107_; lean_object* v_cache_1108_; lean_object* v_aig_1109_; lean_object* v_ref_1110_; lean_object* v___x_1111_; lean_object* v_result_1112_; lean_object* v_cache_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1187_; 
v_a_1103_ = lean_ctor_get_uint8(v_expr_1006_, sizeof(void*)*2 + 8);
v_a_1104_ = lean_ctor_get(v_expr_1006_, 0);
lean_inc_ref(v_a_1104_);
v_a_1105_ = lean_ctor_get(v_expr_1006_, 1);
lean_inc_ref(v_a_1105_);
lean_dec_ref_known(v_expr_1006_, 2);
v___x_1106_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1005_, v_a_1104_, v_cache_1007_);
v_result_1107_ = lean_ctor_get(v___x_1106_, 0);
lean_inc_ref(v_result_1107_);
v_cache_1108_ = lean_ctor_get(v___x_1106_, 1);
lean_inc_ref(v_cache_1108_);
lean_dec_ref(v___x_1106_);
v_aig_1109_ = lean_ctor_get(v_result_1107_, 0);
lean_inc_ref(v_aig_1109_);
v_ref_1110_ = lean_ctor_get(v_result_1107_, 1);
lean_inc_ref(v_ref_1110_);
lean_dec_ref(v_result_1107_);
v___x_1111_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1109_, v_a_1105_, v_cache_1108_);
v_result_1112_ = lean_ctor_get(v___x_1111_, 0);
v_cache_1113_ = lean_ctor_get(v___x_1111_, 1);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1115_ = v___x_1111_;
v_isShared_1116_ = v_isSharedCheck_1187_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_cache_1113_);
lean_inc(v_result_1112_);
lean_dec(v___x_1111_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1187_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v_aig_1117_; lean_object* v_ref_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1186_; 
v_aig_1117_ = lean_ctor_get(v_result_1112_, 0);
v_ref_1118_ = lean_ctor_get(v_result_1112_, 1);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_result_1112_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1120_ = v_result_1112_;
v_isShared_1121_ = v_isSharedCheck_1186_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_ref_1118_);
lean_inc(v_aig_1117_);
lean_dec(v_result_1112_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1186_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v_gate_1122_; uint8_t v_invert_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1185_; 
v_gate_1122_ = lean_ctor_get(v_ref_1110_, 0);
v_invert_1123_ = lean_ctor_get_uint8(v_ref_1110_, sizeof(void*)*1);
v_isSharedCheck_1185_ = !lean_is_exclusive(v_ref_1110_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1125_ = v_ref_1110_;
v_isShared_1126_ = v_isSharedCheck_1185_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_gate_1122_);
lean_dec(v_ref_1110_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1185_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v_lhsRef_1128_; 
if (v_isShared_1126_ == 0)
{
v_lhsRef_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_gate_1122_);
lean_ctor_set_uint8(v_reuseFailAlloc_1184_, sizeof(void*)*1, v_invert_1123_);
v_lhsRef_1128_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
lean_object* v_input_1130_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 0, v_lhsRef_1128_);
v_input_1130_ = v___x_1120_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_lhsRef_1128_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_ref_1118_);
v_input_1130_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
switch(v_a_1103_)
{
case 0:
{
lean_object* v_exprs_1131_; lean_object* v_map_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1143_; 
v_exprs_1131_ = lean_ctor_get(v_cache_1113_, 0);
v_map_1132_ = lean_ctor_get(v_cache_1113_, 1);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_cache_1113_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1134_ = v_cache_1113_;
v_isShared_1135_ = v_isSharedCheck_1143_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_map_1132_);
lean_inc(v_exprs_1131_);
lean_dec(v_cache_1113_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1143_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v_ret_1136_; lean_object* v_cache_1138_; 
v_ret_1136_ = l_Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3(v_aig_1117_, v_input_1130_);
if (v_isShared_1135_ == 0)
{
v_cache_1138_ = v___x_1134_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_exprs_1131_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v_map_1132_);
v_cache_1138_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
lean_object* v___x_1140_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v_cache_1138_);
lean_ctor_set(v___x_1115_, 0, v_ret_1136_);
v___x_1140_ = v___x_1115_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_ret_1136_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_cache_1138_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
}
case 1:
{
lean_object* v_exprs_1144_; lean_object* v_map_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1156_; 
v_exprs_1144_ = lean_ctor_get(v_cache_1113_, 0);
v_map_1145_ = lean_ctor_get(v_cache_1113_, 1);
v_isSharedCheck_1156_ = !lean_is_exclusive(v_cache_1113_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1147_ = v_cache_1113_;
v_isShared_1148_ = v_isSharedCheck_1156_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_map_1145_);
lean_inc(v_exprs_1144_);
lean_dec(v_cache_1113_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1156_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_ret_1149_; lean_object* v_cache_1151_; 
v_ret_1149_ = l_Std_Internal_Sat_AIG_mkXorCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__4(v_aig_1117_, v_input_1130_);
if (v_isShared_1148_ == 0)
{
v_cache_1151_ = v___x_1147_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_exprs_1144_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v_map_1145_);
v_cache_1151_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
lean_object* v___x_1153_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v_cache_1151_);
lean_ctor_set(v___x_1115_, 0, v_ret_1149_);
v___x_1153_ = v___x_1115_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_ret_1149_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_cache_1151_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
case 2:
{
lean_object* v_exprs_1157_; lean_object* v_map_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1169_; 
v_exprs_1157_ = lean_ctor_get(v_cache_1113_, 0);
v_map_1158_ = lean_ctor_get(v_cache_1113_, 1);
v_isSharedCheck_1169_ = !lean_is_exclusive(v_cache_1113_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1160_ = v_cache_1113_;
v_isShared_1161_ = v_isSharedCheck_1169_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_map_1158_);
lean_inc(v_exprs_1157_);
lean_dec(v_cache_1113_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1169_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v_ret_1162_; lean_object* v_cache_1164_; 
v_ret_1162_ = l_Std_Internal_Sat_AIG_mkBEqCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__5(v_aig_1117_, v_input_1130_);
if (v_isShared_1161_ == 0)
{
v_cache_1164_ = v___x_1160_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v_exprs_1157_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_map_1158_);
v_cache_1164_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v_cache_1164_);
lean_ctor_set(v___x_1115_, 0, v_ret_1162_);
v___x_1166_ = v___x_1115_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_ret_1162_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_cache_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
case 3:
{
lean_object* v_exprs_1170_; lean_object* v_map_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1182_; 
v_exprs_1170_ = lean_ctor_get(v_cache_1113_, 0);
v_map_1171_ = lean_ctor_get(v_cache_1113_, 1);
v_isSharedCheck_1182_ = !lean_is_exclusive(v_cache_1113_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1173_ = v_cache_1113_;
v_isShared_1174_ = v_isSharedCheck_1182_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_map_1171_);
lean_inc(v_exprs_1170_);
lean_dec(v_cache_1113_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1182_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v_ret_1175_; lean_object* v_cache_1177_; 
v_ret_1175_ = l_Std_Internal_Sat_AIG_mkOrCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__6(v_aig_1117_, v_input_1130_);
if (v_isShared_1174_ == 0)
{
v_cache_1177_ = v___x_1173_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v_exprs_1170_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v_map_1171_);
v_cache_1177_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1179_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v_cache_1177_);
lean_ctor_set(v___x_1115_, 0, v_ret_1175_);
v___x_1179_ = v___x_1115_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_ret_1175_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_cache_1177_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
return v___x_1179_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
}
case 4:
{
lean_object* v_a_1188_; lean_object* v_a_1189_; lean_object* v_a_1190_; lean_object* v___x_1191_; lean_object* v_result_1192_; lean_object* v_cache_1193_; lean_object* v_aig_1194_; lean_object* v_ref_1195_; lean_object* v___x_1196_; lean_object* v_result_1197_; lean_object* v_cache_1198_; lean_object* v_aig_1199_; lean_object* v_ref_1200_; lean_object* v___x_1201_; lean_object* v_result_1202_; lean_object* v_cache_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1241_; 
v_a_1188_ = lean_ctor_get(v_expr_1006_, 0);
lean_inc_ref(v_a_1188_);
v_a_1189_ = lean_ctor_get(v_expr_1006_, 1);
lean_inc_ref(v_a_1189_);
v_a_1190_ = lean_ctor_get(v_expr_1006_, 2);
lean_inc_ref(v_a_1190_);
lean_dec_ref_known(v_expr_1006_, 3);
v___x_1191_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1005_, v_a_1188_, v_cache_1007_);
v_result_1192_ = lean_ctor_get(v___x_1191_, 0);
lean_inc_ref(v_result_1192_);
v_cache_1193_ = lean_ctor_get(v___x_1191_, 1);
lean_inc_ref(v_cache_1193_);
lean_dec_ref(v___x_1191_);
v_aig_1194_ = lean_ctor_get(v_result_1192_, 0);
lean_inc_ref(v_aig_1194_);
v_ref_1195_ = lean_ctor_get(v_result_1192_, 1);
lean_inc_ref(v_ref_1195_);
lean_dec_ref(v_result_1192_);
v___x_1196_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1194_, v_a_1189_, v_cache_1193_);
v_result_1197_ = lean_ctor_get(v___x_1196_, 0);
lean_inc_ref(v_result_1197_);
v_cache_1198_ = lean_ctor_get(v___x_1196_, 1);
lean_inc_ref(v_cache_1198_);
lean_dec_ref(v___x_1196_);
v_aig_1199_ = lean_ctor_get(v_result_1197_, 0);
lean_inc_ref(v_aig_1199_);
v_ref_1200_ = lean_ctor_get(v_result_1197_, 1);
lean_inc_ref(v_ref_1200_);
lean_dec_ref(v_result_1197_);
v___x_1201_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1199_, v_a_1190_, v_cache_1198_);
v_result_1202_ = lean_ctor_get(v___x_1201_, 0);
v_cache_1203_ = lean_ctor_get(v___x_1201_, 1);
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1205_ = v___x_1201_;
v_isShared_1206_ = v_isSharedCheck_1241_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_cache_1203_);
lean_inc(v_result_1202_);
lean_dec(v___x_1201_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1241_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v_aig_1207_; lean_object* v_ref_1208_; lean_object* v_gate_1209_; uint8_t v_invert_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1240_; 
v_aig_1207_ = lean_ctor_get(v_result_1202_, 0);
lean_inc_ref(v_aig_1207_);
v_ref_1208_ = lean_ctor_get(v_result_1202_, 1);
lean_inc_ref(v_ref_1208_);
lean_dec_ref(v_result_1202_);
v_gate_1209_ = lean_ctor_get(v_ref_1195_, 0);
v_invert_1210_ = lean_ctor_get_uint8(v_ref_1195_, sizeof(void*)*1);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_ref_1195_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1212_ = v_ref_1195_;
v_isShared_1213_ = v_isSharedCheck_1240_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_gate_1209_);
lean_dec(v_ref_1195_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1240_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v_gate_1214_; uint8_t v_invert_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1239_; 
v_gate_1214_ = lean_ctor_get(v_ref_1200_, 0);
v_invert_1215_ = lean_ctor_get_uint8(v_ref_1200_, sizeof(void*)*1);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_ref_1200_);
if (v_isSharedCheck_1239_ == 0)
{
v___x_1217_ = v_ref_1200_;
v_isShared_1218_ = v_isSharedCheck_1239_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_gate_1214_);
lean_dec(v_ref_1200_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1239_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v_exprs_1219_; lean_object* v_map_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1238_; 
v_exprs_1219_ = lean_ctor_get(v_cache_1203_, 0);
v_map_1220_ = lean_ctor_get(v_cache_1203_, 1);
v_isSharedCheck_1238_ = !lean_is_exclusive(v_cache_1203_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1222_ = v_cache_1203_;
v_isShared_1223_ = v_isSharedCheck_1238_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_map_1220_);
lean_inc(v_exprs_1219_);
lean_dec(v_cache_1203_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1238_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v_discrRef_1225_; 
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 0, v_gate_1209_);
v_discrRef_1225_ = v___x_1217_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_gate_1209_);
v_discrRef_1225_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
lean_object* v_lhsRef_1227_; 
lean_ctor_set_uint8(v_discrRef_1225_, sizeof(void*)*1, v_invert_1210_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 0, v_gate_1214_);
v_lhsRef_1227_ = v___x_1212_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_gate_1214_);
v_lhsRef_1227_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v_input_1228_; lean_object* v_ret_1229_; lean_object* v_cache_1231_; 
lean_ctor_set_uint8(v_lhsRef_1227_, sizeof(void*)*1, v_invert_1215_);
v_input_1228_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_input_1228_, 0, v_discrRef_1225_);
lean_ctor_set(v_input_1228_, 1, v_lhsRef_1227_);
lean_ctor_set(v_input_1228_, 2, v_ref_1208_);
v_ret_1229_ = l_Std_Internal_Sat_AIG_mkIfCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__7(v_aig_1207_, v_input_1228_);
if (v_isShared_1223_ == 0)
{
v_cache_1231_ = v___x_1222_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_exprs_1219_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_map_1220_);
v_cache_1231_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
lean_object* v___x_1233_; 
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 1, v_cache_1231_);
lean_ctor_set(v___x_1205_, 0, v_ret_1229_);
v___x_1233_ = v___x_1205_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_ret_1229_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_cache_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(lean_object* v_aig_1242_, lean_object* v_expr_1243_, lean_object* v_cache_1244_){
_start:
{
lean_object* v_map_1245_; lean_object* v___x_1246_; 
v_map_1245_ = lean_ctor_get(v_cache_1244_, 1);
v___x_1246_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg(v_map_1245_, v_expr_1243_);
if (!lean_is_scalar(v___x_1246_))
{
lean_object* v_val_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___y_1278_; lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
lean_dec_ref(v_expr_1243_);
v_val_1274_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_val_1274_);
lean_dec_ref_known(v___x_1246_, 1);
v___x_1275_ = lean_unsigned_to_nat(1u);
v___x_1276_ = lean_nat_shiftr(v_val_1274_, v___x_1275_);
v___x_1282_ = lean_nat_land(v___x_1275_, v_val_1274_);
lean_dec(v_val_1274_);
v___x_1283_ = lean_unsigned_to_nat(0u);
v___x_1284_ = lean_nat_dec_eq(v___x_1282_, v___x_1283_);
lean_dec(v___x_1282_);
if (v___x_1284_ == 0)
{
uint8_t v___x_1285_; 
v___x_1285_ = 1;
v___y_1278_ = v___x_1285_;
goto v___jp_1277_;
}
else
{
uint8_t v___x_1286_; 
v___x_1286_ = 0;
v___y_1278_ = v___x_1286_;
goto v___jp_1277_;
}
v___jp_1277_:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1279_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1279_, 0, v___x_1276_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*1, v___y_1278_);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_aig_1242_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set(v___x_1281_, 1, v_cache_1244_);
return v___x_1281_;
}
}
else
{
lean_object* v___x_1247_; lean_object* v_cache_1248_; lean_object* v_result_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1273_; 
lean_inc_ref(v_expr_1243_);
v___x_1247_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go(v_aig_1242_, v_expr_1243_, v_cache_1244_);
v_cache_1248_ = lean_ctor_get(v___x_1247_, 1);
v_result_1249_ = lean_ctor_get(v___x_1247_, 0);
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1251_ = v___x_1247_;
v_isShared_1252_ = v_isSharedCheck_1273_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_cache_1248_);
lean_inc(v_result_1249_);
lean_dec(v___x_1247_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1273_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v_ref_1253_; lean_object* v_exprs_1254_; lean_object* v_map_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1272_; 
v_ref_1253_ = lean_ctor_get(v_result_1249_, 1);
v_exprs_1254_ = lean_ctor_get(v_cache_1248_, 0);
v_map_1255_ = lean_ctor_get(v_cache_1248_, 1);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_cache_1248_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1257_ = v_cache_1248_;
v_isShared_1258_ = v_isSharedCheck_1272_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_map_1255_);
lean_inc(v_exprs_1254_);
lean_dec(v_cache_1248_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1272_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_gate_1259_; uint8_t v_invert_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1267_; 
v_gate_1259_ = lean_ctor_get(v_ref_1253_, 0);
v_invert_1260_ = lean_ctor_get_uint8(v_ref_1253_, sizeof(void*)*1);
v___x_1261_ = lean_unsigned_to_nat(2u);
v___x_1262_ = lean_nat_mul(v_gate_1259_, v___x_1261_);
v___x_1263_ = l_Bool_toNat(v_invert_1260_);
v___x_1264_ = lean_nat_lor(v___x_1262_, v___x_1263_);
lean_dec(v___x_1263_);
lean_dec(v___x_1262_);
v___x_1265_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1___redArg(v_map_1255_, v_expr_1243_, v___x_1264_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1265_);
v___x_1267_ = v___x_1257_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_exprs_1254_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v___x_1265_);
v___x_1267_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1269_; 
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v___x_1267_);
v___x_1269_ = v___x_1251_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v_result_1249_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0(lean_object* v_00_u03b2_1287_, lean_object* v_m_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v___x_1290_; 
v___x_1290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___redArg(v_m_1288_, v_a_1289_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0___boxed(lean_object* v_00_u03b2_1291_, lean_object* v_m_1292_, lean_object* v_a_1293_){
_start:
{
lean_object* v_res_1294_; 
v_res_1294_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0(v_00_u03b2_1291_, v_m_1292_, v_a_1293_);
lean_dec_ref(v_a_1293_);
lean_dec_ref(v_m_1292_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1(lean_object* v_00_u03b2_1295_, lean_object* v_m_1296_, lean_object* v_a_1297_, lean_object* v_b_1298_){
_start:
{
lean_object* v___x_1299_; 
v___x_1299_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1___redArg(v_m_1296_, v_a_1297_, v_b_1298_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0(lean_object* v_00_u03b2_1300_, lean_object* v_a_1301_, lean_object* v_x_1302_){
_start:
{
lean_object* v___x_1303_; 
v___x_1303_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___redArg(v_a_1301_, v_x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1304_, lean_object* v_a_1305_, lean_object* v_x_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__0_spec__0(v_00_u03b2_1304_, v_a_1305_, v_x_1306_);
lean_dec(v_x_1306_);
lean_dec_ref(v_a_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2(lean_object* v_00_u03b2_1308_, lean_object* v_a_1309_, lean_object* v_x_1310_){
_start:
{
uint8_t v___x_1311_; 
v___x_1311_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___redArg(v_a_1309_, v_x_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1312_, lean_object* v_a_1313_, lean_object* v_x_1314_){
_start:
{
uint8_t v_res_1315_; lean_object* v_r_1316_; 
v_res_1315_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__2(v_00_u03b2_1312_, v_a_1313_, v_x_1314_);
lean_dec(v_x_1314_);
lean_dec_ref(v_a_1313_);
v_r_1316_ = lean_box(v_res_1315_);
return v_r_1316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3(lean_object* v_00_u03b2_1317_, lean_object* v_data_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3___redArg(v_data_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4(lean_object* v_00_u03b2_1320_, lean_object* v_a_1321_, lean_object* v_b_1322_, lean_object* v_x_1323_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__4___redArg(v_a_1321_, v_b_1322_, v_x_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_1325_, lean_object* v_i_1326_, lean_object* v_source_1327_, lean_object* v_target_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5___redArg(v_i_1326_, v_source_1327_, v_target_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9(lean_object* v_00_u03b2_1330_, lean_object* v_m_1331_, lean_object* v_a_1332_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___redArg(v_m_1331_, v_a_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9___boxed(lean_object* v_00_u03b2_1334_, lean_object* v_m_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9(v_00_u03b2_1334_, v_m_1335_, v_a_1336_);
lean_dec_ref(v_m_1335_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11(lean_object* v_00_u03b2_1338_, lean_object* v_m_1339_, lean_object* v_a_1340_, lean_object* v_b_1341_){
_start:
{
lean_object* v___x_1342_; 
v___x_1342_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11___redArg(v_m_1339_, v_a_1340_, v_b_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11(lean_object* v_00_u03b2_1343_, lean_object* v_x_1344_, lean_object* v_x_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache_spec__1_spec__3_spec__5_spec__11___redArg(v_x_1344_, v_x_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16(lean_object* v_00_u03b2_1347_, lean_object* v_a_1348_, lean_object* v_x_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__9_spec__16___redArg(v_a_1348_, v_x_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19(lean_object* v_00_u03b2_1351_, lean_object* v_a_1352_, lean_object* v_x_1353_){
_start:
{
uint8_t v___x_1354_; 
v___x_1354_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___redArg(v_a_1352_, v_x_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19___boxed(lean_object* v_00_u03b2_1355_, lean_object* v_a_1356_, lean_object* v_x_1357_){
_start:
{
uint8_t v_res_1358_; lean_object* v_r_1359_; 
v_res_1358_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__19(v_00_u03b2_1355_, v_a_1356_, v_x_1357_);
v_r_1359_ = lean_box(v_res_1358_);
return v_r_1359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20(lean_object* v_00_u03b2_1360_, lean_object* v_data_1361_){
_start:
{
lean_object* v___x_1362_; 
v___x_1362_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20___redArg(v_data_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21(lean_object* v_00_u03b2_1363_, lean_object* v_a_1364_, lean_object* v_b_1365_, lean_object* v_x_1366_){
_start:
{
lean_object* v___x_1367_; 
v___x_1367_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__21___redArg(v_a_1364_, v_b_1365_, v_x_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21(lean_object* v_00_u03b2_1368_, lean_object* v_i_1369_, lean_object* v_source_1370_, lean_object* v_target_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21___redArg(v_i_1369_, v_source_1370_, v_target_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22(lean_object* v_00_u03b2_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_Internal_Sat_AIG_mkGateCached_go___at___00Std_Internal_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3_spec__7_spec__11_spec__20_spec__21_spec__22___redArg(v_x_1374_, v_x_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache(lean_object* v_expr_1377_, lean_object* v_aig_1378_, lean_object* v_cache_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v_aig_1378_, v_expr_1377_, v_cache_1379_);
return v___x_1380_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1385_ = lean_box(0);
v___x_1386_ = lean_unsigned_to_nat(16u);
v___x_1387_ = lean_mk_array(v___x_1386_, v___x_1385_);
return v___x_1387_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1388_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1, &l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__1);
v___x_1389_ = lean_unsigned_to_nat(0u);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1389_);
lean_ctor_set(v___x_1390_, 1, v___x_1388_);
return v___x_1390_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1391_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2, &l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__2);
v___x_1392_ = ((lean_object*)(l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__0));
v___x_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___x_1391_);
return v___x_1393_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0(void){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3, &l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0___closed__3);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblast(lean_object* v_expr_1395_){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v_result_1399_; 
v___x_1396_ = l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0;
v___x_1397_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2, &l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_Cache_empty___redArg___closed__2);
v___x_1398_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_goCache(v___x_1396_, v_expr_1395_, v___x_1397_);
v_result_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc_ref(v_result_1399_);
lean_dec_ref(v___x_1398_);
return v_result_1399_;
}
}
lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Pred(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0 = _init_l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0();
lean_mark_persistent(l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Pred(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Substructure(builtin);
}
#ifdef __cplusplus
}
#endif
