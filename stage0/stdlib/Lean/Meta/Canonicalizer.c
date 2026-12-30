// Lean compiler output
// Module: Lean.Meta.Canonicalizer
// Imports: public import Lean.Util.ShareCommon public import Lean.Meta.FunInfo public import Std.Data.HashMap.Raw import Init.Data.Range.Polymorphic.Iterators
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
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isExplicit(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_instDecidableEqUInt64___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instHashableUInt64___lam__0___boxed(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__0 = (const lean_object*)&l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__1 = (const lean_object*)&l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instInhabitedExprVisited;
LEAN_EXPORT uint8_t l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0 = (const lean_object*)&l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Canonicalizer_instBEqExprVisited = (const lean_object*)&l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0 = (const lean_object*)&l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Canonicalizer_instHashableExprVisited = (const lean_object*)&l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0;
static lean_once_cell_t l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1;
static lean_once_cell_t l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instInhabitedState;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8(lean_object*, uint64_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__0_value),((lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__1 = (const lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(187, 6, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0;
static const lean_closure_object l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableUInt64___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_canon(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2, &l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2_once, _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default___closed__2);
return v___x_7_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default;
return v___x_8_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0(lean_object* v_a_9_, lean_object* v_b_10_){
_start:
{
size_t v___x_11_; size_t v___x_12_; uint8_t v___x_13_; 
v___x_11_ = lean_ptr_addr(v_a_9_);
v___x_12_ = lean_ptr_addr(v_b_10_);
v___x_13_ = lean_usize_dec_eq(v___x_11_, v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0___boxed(lean_object* v_a_14_, lean_object* v_b_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0(v_a_14_, v_b_15_);
lean_dec_ref(v_b_15_);
lean_dec_ref(v_a_14_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0(lean_object* v_a_20_){
_start:
{
size_t v___x_21_; uint64_t v___x_22_; 
v___x_21_ = lean_ptr_addr(v_a_20_);
v___x_22_ = lean_usize_to_uint64(v___x_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0___boxed(lean_object* v_a_23_){
_start:
{
uint64_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0(v_a_23_);
lean_dec_ref(v_a_23_);
v_r_25_ = lean_box_uint64(v_res_24_);
return v_r_25_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_box(0);
v___x_29_ = lean_unsigned_to_nat(16u);
v___x_30_ = lean_mk_array(v___x_29_, v___x_28_);
return v___x_30_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_obj_once(&l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0, &l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0_once, _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__0);
v___x_32_ = lean_unsigned_to_nat(0u);
v___x_33_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_obj_once(&l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1, &l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1_once, _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__1);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_34_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_Meta_Canonicalizer_instInhabitedState(void){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = lean_obj_once(&l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2, &l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2_once, _init_l_Lean_Meta_Canonicalizer_instInhabitedState___closed__2);
return v___x_36_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(lean_object* v_x_37_, uint8_t v_transparency_38_, lean_object* v_s_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = lean_st_mk_ref(v_s_39_);
v___x_46_ = lean_box(v_transparency_38_);
lean_inc(v_a_43_);
lean_inc_ref(v_a_42_);
lean_inc(v_a_41_);
lean_inc_ref(v_a_40_);
lean_inc(v___x_45_);
v___x_47_ = lean_apply_7(v_x_37_, v___x_46_, v___x_45_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, lean_box(0));
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v___x_49_; uint8_t v_tag_50_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
lean_inc(v_a_48_);
lean_dec_ref_known(v___x_47_, 1);
v___x_49_ = lean_st_ref_get(v___x_45_);
lean_dec(v___x_45_);
lean_dec(v___x_49_);
v_tag_50_ = 0;
struct lean_results_1 _res = {v_a_48_, v_tag_50_};
return _res;
}
else
{
lean_dec(v___x_45_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_47_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_47_);
lean_dec_ref(v___x_47_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg___boxed(lean_object* v_x_51_, lean_object* v_transparency_52_, lean_object* v_s_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
uint8_t v_transparency_boxed_59_; lean_object* v_res_60_; 
v_transparency_boxed_59_ = lean_unbox(v_transparency_52_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(v_x_51_, v_transparency_boxed_59_, v_s_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run_x27(lean_object* v_00_u03b1_61_, lean_object* v_x_62_, uint8_t v_transparency_63_, lean_object* v_s_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
return l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(v_x_62_, v_transparency_63_, v_s_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run_x27___boxed(lean_object* v_00_u03b1_72_, lean_object* v_x_73_, lean_object* v_transparency_74_, lean_object* v_s_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
uint8_t v_transparency_boxed_81_; lean_object* v_res_82_; 
v_transparency_boxed_81_ = lean_unbox(v_transparency_74_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_CanonM_run_x27(v_00_u03b1_72_, v_x_73_, v_transparency_boxed_81_, v_s_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run___redArg(lean_object* v_x_83_, uint8_t v_transparency_84_, lean_object* v_s_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = lean_st_mk_ref(v_s_85_);
v___x_92_ = lean_box(v_transparency_84_);
lean_inc(v_a_89_);
lean_inc_ref(v_a_88_);
lean_inc(v_a_87_);
lean_inc_ref(v_a_86_);
lean_inc(v___x_91_);
v___x_93_ = lean_apply_7(v_x_83_, v___x_92_, v___x_91_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, lean_box(0));
if (lean_ptr_tag(v___x_93_) == 0)
{
lean_object* v_a_94_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v_tag_97_; 
v_a_94_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_94_);
lean_dec_ref_known(v___x_93_, 1);
v___x_95_ = lean_st_ref_get(v___x_91_);
lean_dec(v___x_91_);
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v_a_94_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
else
{
lean_object* v_a_98_; uint8_t v_tag_99_; 
lean_dec(v___x_91_);
v_a_98_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_93_, 1);
v_tag_99_ = 1;
struct lean_results_1 _res = {v_a_98_, v_tag_99_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run___redArg___boxed(lean_object* v_x_100_, lean_object* v_transparency_101_, lean_object* v_s_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
uint8_t v_transparency_boxed_108_; lean_object* v_res_109_; 
v_transparency_boxed_108_ = lean_unbox(v_transparency_101_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_CanonM_run___redArg(v_x_100_, v_transparency_boxed_108_, v_s_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run(lean_object* v_00_u03b1_110_, lean_object* v_x_111_, uint8_t v_transparency_112_, lean_object* v_s_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
return l_Lean_Meta_Canonicalizer_CanonM_run___redArg(v_x_111_, v_transparency_112_, v_s_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_CanonM_run___boxed(lean_object* v_00_u03b1_121_, lean_object* v_x_122_, lean_object* v_transparency_123_, lean_object* v_s_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
uint8_t v_transparency_boxed_130_; lean_object* v_res_131_; 
v_transparency_boxed_130_ = lean_unbox(v_transparency_123_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_CanonM_run(v_00_u03b1_121_, v_x_122_, v_transparency_boxed_130_, v_s_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__1(lean_object* v_e_132_, lean_object* v_____do__lift_133_){
_start:
{
lean_object* v_cache_134_; lean_object* v_buckets_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v_cache_134_ = lean_ctor_get(v_____do__lift_133_, 0);
v_buckets_135_ = lean_ctor_get(v_cache_134_, 1);
v___x_136_ = lean_unsigned_to_nat(0u);
v___x_137_ = lean_array_get_size(v_buckets_135_);
v___x_138_ = lean_nat_dec_lt(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; 
lean_dec_ref(v_e_132_);
v___x_139_ = lean_box(0);
return v___x_139_;
}
else
{
lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___x_142_; 
v___f_140_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0));
v___f_141_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0));
v___x_142_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_140_, v___f_141_, v_cache_134_, v_e_132_);
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__1___boxed(lean_object* v_e_143_, lean_object* v_____do__lift_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__1(v_e_143_, v_____do__lift_144_);
lean_dec_ref(v_____do__lift_144_);
return v_res_145_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___redArg(lean_object* v_e_146_, uint64_t v_key_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___f_150_; lean_object* v___f_151_; lean_object* v___x_152_; lean_object* v_fst_154_; lean_object* v_snd_155_; lean_object* v_cache_158_; lean_object* v_keyToExprs_159_; lean_object* v_buckets_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___f_150_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0));
v___f_151_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0));
v___x_152_ = lean_st_ref_take(v_a_148_);
v_cache_158_ = lean_ctor_get(v___x_152_, 0);
v_keyToExprs_159_ = lean_ctor_get(v___x_152_, 1);
v_buckets_160_ = lean_ctor_get(v_cache_158_, 1);
v___x_161_ = lean_box(0);
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = lean_array_get_size(v_buckets_160_);
v___x_164_ = lean_nat_dec_lt(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_dec_ref(v_e_146_);
v_fst_154_ = v___x_161_;
v_snd_155_ = v___x_152_;
goto v___jp_153_;
}
else
{
lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_173_; 
lean_inc_ref(v_keyToExprs_159_);
lean_inc_ref(v_cache_158_);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_173_ == 0)
{
lean_object* v_unused_174_; lean_object* v_unused_175_; 
v_unused_174_ = lean_ctor_get(v___x_152_, 1);
lean_dec(v_unused_174_);
v_unused_175_ = lean_ctor_get(v___x_152_, 0);
lean_dec(v_unused_175_);
v___x_166_ = v___x_152_;
v_isShared_167_ = v_isSharedCheck_173_;
goto v_resetjp_165_;
}
else
{
lean_dec(v___x_152_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_173_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_168_ = lean_box_uint64(v_key_147_);
v___x_169_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_150_, v___f_151_, v_cache_158_, v_e_146_, v___x_168_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 0, v___x_169_);
v___x_171_ = v___x_166_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_keyToExprs_159_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
v_fst_154_ = v___x_161_;
v_snd_155_ = v___x_171_;
goto v___jp_153_;
}
}
}
v___jp_153_:
{
lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_156_ = lean_st_ref_put(v_a_148_, v_snd_155_);
v_tag_157_ = 0;
struct lean_results_1 _res = {v_fst_154_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___redArg___boxed(lean_object* v_e_176_, lean_object* v_key_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
uint64_t v_key_boxed_180_; lean_object* v_res_181_; 
v_key_boxed_180_ = lean_unbox_uint64(v_key_177_);
lean_dec_ref(v_key_177_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___redArg(v_e_176_, v_key_boxed_180_, v_a_178_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v_a_178_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8(lean_object* v_e_182_, uint64_t v_key_183_, uint8_t v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___f_191_; lean_object* v___f_192_; lean_object* v___x_193_; lean_object* v_fst_195_; lean_object* v_snd_196_; lean_object* v_cache_199_; lean_object* v_keyToExprs_200_; lean_object* v_buckets_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v___f_191_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instBEqExprVisited___closed__0));
v___f_192_ = ((lean_object*)(l_Lean_Meta_Canonicalizer_instHashableExprVisited___closed__0));
v___x_193_ = lean_st_ref_take(v_a_185_);
v_cache_199_ = lean_ctor_get(v___x_193_, 0);
v_keyToExprs_200_ = lean_ctor_get(v___x_193_, 1);
v_buckets_201_ = lean_ctor_get(v_cache_199_, 1);
v___x_202_ = lean_box(0);
v___x_203_ = lean_unsigned_to_nat(0u);
v___x_204_ = lean_array_get_size(v_buckets_201_);
v___x_205_ = lean_nat_dec_lt(v___x_203_, v___x_204_);
if (v___x_205_ == 0)
{
lean_dec_ref(v_e_182_);
v_fst_195_ = v___x_202_;
v_snd_196_ = v___x_193_;
goto v___jp_194_;
}
else
{
lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_214_; 
lean_inc_ref(v_keyToExprs_200_);
lean_inc_ref(v_cache_199_);
v_isSharedCheck_214_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_214_ == 0)
{
lean_object* v_unused_215_; lean_object* v_unused_216_; 
v_unused_215_ = lean_ctor_get(v___x_193_, 1);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v___x_193_, 0);
lean_dec(v_unused_216_);
v___x_207_ = v___x_193_;
v_isShared_208_ = v_isSharedCheck_214_;
goto v_resetjp_206_;
}
else
{
lean_dec(v___x_193_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_214_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_209_ = lean_box_uint64(v_key_183_);
v___x_210_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_191_, v___f_192_, v_cache_199_, v_e_182_, v___x_209_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 0, v___x_210_);
v___x_212_ = v___x_207_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_keyToExprs_200_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
v_fst_195_ = v___x_202_;
v_snd_196_ = v___x_212_;
goto v___jp_194_;
}
}
}
v___jp_194_:
{
lean_object* v___x_197_; uint8_t v_tag_198_; 
v___x_197_ = lean_st_ref_put(v_a_185_, v_snd_196_);
v_tag_198_ = 0;
struct lean_results_1 _res = {v_fst_195_, v_tag_198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8___boxed(lean_object* v_e_217_, lean_object* v_key_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
uint64_t v_key_boxed_226_; uint8_t v_a_boxed_227_; lean_object* v_res_228_; 
v_key_boxed_226_ = lean_unbox_uint64(v_key_218_);
lean_dec_ref(v_key_218_);
v_a_boxed_227_ = lean_unbox(v_a_219_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_unsafe__8(v_e_217_, v_key_boxed_226_, v_a_boxed_227_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
return v_res_228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(lean_object* v_e_229_, lean_object* v___y_230_){
_start:
{
uint8_t v___x_232_; 
v___x_232_ = l_Lean_Expr_hasMVar(v_e_229_);
if (v___x_232_ == 0)
{
uint8_t v_tag_233_; 
v_tag_233_ = 0;
struct lean_results_1 _res = {v_e_229_, v_tag_233_};
return _res;
}
else
{
lean_object* v___x_234_; lean_object* v_mctx_235_; lean_object* v___x_236_; lean_object* v_fst_237_; lean_object* v_snd_238_; lean_object* v___x_239_; lean_object* v_cache_240_; lean_object* v_zetaDeltaFVarIds_241_; lean_object* v_postponed_242_; lean_object* v_diag_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_252_; 
v___x_234_ = lean_st_ref_get(v___y_230_);
v_mctx_235_ = lean_ctor_get(v___x_234_, 0);
lean_inc_ref(v_mctx_235_);
lean_dec(v___x_234_);
v___x_236_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_229_, v_mctx_235_);
v_fst_237_ = lean_ctor_get(v___x_236_, 0);
lean_inc(v_fst_237_);
v_snd_238_ = lean_ctor_get(v___x_236_, 1);
lean_inc(v_snd_238_);
lean_dec_ref(v___x_236_);
v___x_239_ = lean_st_ref_take(v___y_230_);
v_cache_240_ = lean_ctor_get(v___x_239_, 1);
v_zetaDeltaFVarIds_241_ = lean_ctor_get(v___x_239_, 2);
v_postponed_242_ = lean_ctor_get(v___x_239_, 3);
v_diag_243_ = lean_ctor_get(v___x_239_, 4);
v_isSharedCheck_252_ = !lean_is_exclusive(v___x_239_);
if (v_isSharedCheck_252_ == 0)
{
lean_object* v_unused_253_; 
v_unused_253_ = lean_ctor_get(v___x_239_, 0);
lean_dec(v_unused_253_);
v___x_245_ = v___x_239_;
v_isShared_246_ = v_isSharedCheck_252_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_diag_243_);
lean_inc(v_postponed_242_);
lean_inc(v_zetaDeltaFVarIds_241_);
lean_inc(v_cache_240_);
lean_dec(v___x_239_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_252_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_248_; 
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 0, v_snd_238_);
v___x_248_ = v___x_245_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_snd_238_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_cache_240_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_zetaDeltaFVarIds_241_);
lean_ctor_set(v_reuseFailAlloc_251_, 3, v_postponed_242_);
lean_ctor_set(v_reuseFailAlloc_251_, 4, v_diag_243_);
v___x_248_ = v_reuseFailAlloc_251_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_249_; uint8_t v_tag_250_; 
v___x_249_ = lean_st_ref_put(v___y_230_, v___x_248_);
v_tag_250_ = 0;
struct lean_results_1 _res = {v_fst_237_, v_tag_250_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg___boxed(lean_object* v_e_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(v_e_254_, v___y_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v___y_255_);
return v_res_257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1(lean_object* v_e_258_, uint8_t v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(v_e_258_, v___y_262_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___boxed(lean_object* v_e_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
uint8_t v___y_11141__boxed_276_; lean_object* v_res_277_; 
v___y_11141__boxed_276_ = lean_unbox(v___y_269_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1(v_e_268_, v___y_11141__boxed_276_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_277_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec(v___y_270_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg(lean_object* v_a_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_key_281_; lean_object* v_value_282_; lean_object* v_tail_283_; size_t v___x_284_; size_t v___x_285_; uint8_t v___x_286_; 
v_key_281_ = lean_ctor_get(v_x_279_, 0);
v_value_282_ = lean_ctor_get(v_x_279_, 1);
v_tail_283_ = lean_ctor_get(v_x_279_, 2);
v___x_284_ = lean_ptr_addr(v_key_281_);
v___x_285_ = lean_ptr_addr(v_a_278_);
v___x_286_ = lean_usize_dec_eq(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
v_x_279_ = v_tail_283_;
goto _start;
}
else
{
lean_object* v___x_288_; 
lean_inc(v_value_282_);
v___x_288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_288_, 0, v_value_282_);
return v___x_288_;
}
}
else
{
lean_object* v___x_280_; 
v___x_280_ = lean_box(0);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg___boxed(lean_object* v_a_289_, lean_object* v_x_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg(v_a_289_, v_x_290_);
lean_dec(v_x_290_);
lean_dec_ref(v_a_289_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg(lean_object* v_m_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_buckets_294_; lean_object* v___x_295_; size_t v___x_296_; uint64_t v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; uint64_t v_fold_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; size_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v_buckets_294_ = lean_ctor_get(v_m_292_, 1);
v___x_295_ = lean_array_get_size(v_buckets_294_);
v___x_296_ = lean_ptr_addr(v_a_293_);
v___x_297_ = lean_usize_to_uint64(v___x_296_);
v___x_298_ = 32ULL;
v___x_299_ = lean_uint64_shift_right(v___x_297_, v___x_298_);
v_fold_300_ = lean_uint64_xor(v___x_297_, v___x_299_);
v___x_301_ = 16ULL;
v___x_302_ = lean_uint64_shift_right(v_fold_300_, v___x_301_);
v___x_303_ = lean_uint64_xor(v_fold_300_, v___x_302_);
v___x_304_ = lean_uint64_to_usize(v___x_303_);
v___x_305_ = lean_usize_of_nat(v___x_295_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_sub(v___x_305_, v___x_306_);
v___x_308_ = lean_usize_land(v___x_304_, v___x_307_);
v___x_309_ = lean_array_uget_borrowed(v_buckets_294_, v___x_308_);
v___x_310_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg(v_a_293_, v___x_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg___boxed(lean_object* v_m_311_, lean_object* v_a_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg(v_m_311_, v_a_312_);
lean_dec_ref(v_a_312_);
lean_dec_ref(v_m_311_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_x_314_, lean_object* v_x_315_){
_start:
{
if (!lean_is_scalar(v_x_315_))
{
lean_object* v_key_316_; lean_object* v_value_317_; lean_object* v_tail_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_342_; 
v_key_316_ = lean_ctor_get(v_x_315_, 0);
v_value_317_ = lean_ctor_get(v_x_315_, 1);
v_tail_318_ = lean_ctor_get(v_x_315_, 2);
v_isSharedCheck_342_ = !lean_is_exclusive(v_x_315_);
if (v_isSharedCheck_342_ == 0)
{
v___x_320_ = v_x_315_;
v_isShared_321_ = v_isSharedCheck_342_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_tail_318_);
lean_inc(v_value_317_);
lean_inc(v_key_316_);
lean_dec(v_x_315_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_342_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; size_t v___x_323_; uint64_t v___x_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v_fold_327_; uint64_t v___x_328_; uint64_t v___x_329_; uint64_t v___x_330_; size_t v___x_331_; size_t v___x_332_; size_t v___x_333_; size_t v___x_334_; size_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_322_ = lean_array_get_size(v_x_314_);
v___x_323_ = lean_ptr_addr(v_key_316_);
v___x_324_ = lean_usize_to_uint64(v___x_323_);
v___x_325_ = 32ULL;
v___x_326_ = lean_uint64_shift_right(v___x_324_, v___x_325_);
v_fold_327_ = lean_uint64_xor(v___x_324_, v___x_326_);
v___x_328_ = 16ULL;
v___x_329_ = lean_uint64_shift_right(v_fold_327_, v___x_328_);
v___x_330_ = lean_uint64_xor(v_fold_327_, v___x_329_);
v___x_331_ = lean_uint64_to_usize(v___x_330_);
v___x_332_ = lean_usize_of_nat(v___x_322_);
v___x_333_ = ((size_t)1ULL);
v___x_334_ = lean_usize_sub(v___x_332_, v___x_333_);
v___x_335_ = lean_usize_land(v___x_331_, v___x_334_);
v___x_336_ = lean_array_uget_borrowed(v_x_314_, v___x_335_);
lean_inc(v___x_336_);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 2, v___x_336_);
v___x_338_ = v___x_320_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_key_316_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_value_317_);
lean_ctor_set(v_reuseFailAlloc_341_, 2, v___x_336_);
v___x_338_ = v_reuseFailAlloc_341_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; 
v___x_339_ = lean_array_uset(v_x_314_, v___x_335_, v___x_338_);
v_x_314_ = v___x_339_;
v_x_315_ = v_tail_318_;
goto _start;
}
}
}
else
{
return v_x_314_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3___redArg(lean_object* v_i_343_, lean_object* v_source_344_, lean_object* v_target_345_){
_start:
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = lean_array_get_size(v_source_344_);
v___x_347_ = lean_nat_dec_lt(v_i_343_, v___x_346_);
if (v___x_347_ == 0)
{
lean_dec_ref(v_source_344_);
lean_dec(v_i_343_);
return v_target_345_;
}
else
{
lean_object* v_xs_348_; lean_object* v_es_349_; lean_object* v___x_350_; lean_object* v_source_351_; lean_object* v_target_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v_xs_348_ = lean_ensure_exclusive_array(v_source_344_);
v_es_349_ = lean_array_fget_borrowed(v_xs_348_, v_i_343_);
v___x_350_ = lean_box(0);
v_source_351_ = lean_array_fset_exclusive_no_dec(v_xs_348_, v_i_343_, v___x_350_);
v_target_352_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6___redArg(v_target_345_, v_es_349_);
v___x_353_ = lean_unsigned_to_nat(1u);
v___x_354_ = lean_nat_add(v_i_343_, v___x_353_);
lean_dec(v_i_343_);
v_i_343_ = v___x_354_;
v_source_344_ = v_source_351_;
v_target_345_ = v_target_352_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1___redArg(lean_object* v_data_356_){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v_nbuckets_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_357_ = lean_array_get_size(v_data_356_);
v___x_358_ = lean_unsigned_to_nat(2u);
v_nbuckets_359_ = lean_nat_mul(v___x_357_, v___x_358_);
v___x_360_ = lean_unsigned_to_nat(0u);
v___x_361_ = lean_box(0);
v___x_362_ = lean_mk_array(v_nbuckets_359_, v___x_361_);
v___x_363_ = lean_array_propagate_mark(v_data_356_, v___x_362_);
v___x_364_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3___redArg(v___x_360_, v_data_356_, v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2___redArg(lean_object* v_a_365_, lean_object* v_b_366_, lean_object* v_x_367_){
_start:
{
if (!lean_is_scalar(v_x_367_))
{
lean_object* v_key_368_; lean_object* v_value_369_; lean_object* v_tail_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_384_; 
v_key_368_ = lean_ctor_get(v_x_367_, 0);
v_value_369_ = lean_ctor_get(v_x_367_, 1);
v_tail_370_ = lean_ctor_get(v_x_367_, 2);
v_isSharedCheck_384_ = !lean_is_exclusive(v_x_367_);
if (v_isSharedCheck_384_ == 0)
{
v___x_372_ = v_x_367_;
v_isShared_373_ = v_isSharedCheck_384_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_tail_370_);
lean_inc(v_value_369_);
lean_inc(v_key_368_);
lean_dec(v_x_367_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_384_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
size_t v___x_374_; size_t v___x_375_; uint8_t v___x_376_; 
v___x_374_ = lean_ptr_addr(v_key_368_);
v___x_375_ = lean_ptr_addr(v_a_365_);
v___x_376_ = lean_usize_dec_eq(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_379_; 
v___x_377_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2___redArg(v_a_365_, v_b_366_, v_tail_370_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 2, v___x_377_);
v___x_379_ = v___x_372_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_key_368_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_value_369_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v___x_377_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
else
{
lean_object* v___x_382_; 
lean_dec(v_value_369_);
lean_dec(v_key_368_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 1, v_b_366_);
lean_ctor_set(v___x_372_, 0, v_a_365_);
v___x_382_ = v___x_372_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_a_365_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_b_366_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_tail_370_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
else
{
lean_dec(v_b_366_);
lean_dec_ref(v_a_365_);
return v_x_367_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg(lean_object* v_a_385_, lean_object* v_x_386_){
_start:
{
if (!lean_is_scalar(v_x_386_))
{
lean_object* v_key_388_; lean_object* v_tail_389_; size_t v___x_390_; size_t v___x_391_; uint8_t v___x_392_; 
v_key_388_ = lean_ctor_get(v_x_386_, 0);
v_tail_389_ = lean_ctor_get(v_x_386_, 2);
v___x_390_ = lean_ptr_addr(v_key_388_);
v___x_391_ = lean_ptr_addr(v_a_385_);
v___x_392_ = lean_usize_dec_eq(v___x_390_, v___x_391_);
if (v___x_392_ == 0)
{
v_x_386_ = v_tail_389_;
goto _start;
}
else
{
return v___x_392_;
}
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg___boxed(lean_object* v_a_394_, lean_object* v_x_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg(v_a_394_, v_x_395_);
lean_dec(v_x_395_);
lean_dec_ref(v_a_394_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0___redArg(lean_object* v_m_398_, lean_object* v_a_399_, lean_object* v_b_400_){
_start:
{
lean_object* v_size_401_; lean_object* v_buckets_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_446_; 
v_size_401_ = lean_ctor_get(v_m_398_, 0);
v_buckets_402_ = lean_ctor_get(v_m_398_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v_m_398_);
if (v_isSharedCheck_446_ == 0)
{
v___x_404_ = v_m_398_;
v_isShared_405_ = v_isSharedCheck_446_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_buckets_402_);
lean_inc(v_size_401_);
lean_dec(v_m_398_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_446_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v___x_406_; size_t v___x_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v_fold_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; size_t v___x_415_; size_t v___x_416_; size_t v___x_417_; size_t v___x_418_; size_t v___x_419_; lean_object* v_bkt_420_; uint8_t v___x_421_; 
v___x_406_ = lean_array_get_size(v_buckets_402_);
v___x_407_ = lean_ptr_addr(v_a_399_);
v___x_408_ = lean_usize_to_uint64(v___x_407_);
v___x_409_ = 32ULL;
v___x_410_ = lean_uint64_shift_right(v___x_408_, v___x_409_);
v_fold_411_ = lean_uint64_xor(v___x_408_, v___x_410_);
v___x_412_ = 16ULL;
v___x_413_ = lean_uint64_shift_right(v_fold_411_, v___x_412_);
v___x_414_ = lean_uint64_xor(v_fold_411_, v___x_413_);
v___x_415_ = lean_uint64_to_usize(v___x_414_);
v___x_416_ = lean_usize_of_nat(v___x_406_);
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_sub(v___x_416_, v___x_417_);
v___x_419_ = lean_usize_land(v___x_415_, v___x_418_);
v_bkt_420_ = lean_array_uget_borrowed(v_buckets_402_, v___x_419_);
v___x_421_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg(v_a_399_, v_bkt_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; lean_object* v_size_x27_423_; lean_object* v___x_424_; lean_object* v_buckets_x27_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_422_ = lean_unsigned_to_nat(1u);
v_size_x27_423_ = lean_nat_add(v_size_401_, v___x_422_);
lean_dec(v_size_401_);
lean_inc(v_bkt_420_);
v___x_424_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_424_, 0, v_a_399_);
lean_ctor_set(v___x_424_, 1, v_b_400_);
lean_ctor_set(v___x_424_, 2, v_bkt_420_);
v_buckets_x27_425_ = lean_array_uset(v_buckets_402_, v___x_419_, v___x_424_);
v___x_426_ = lean_unsigned_to_nat(4u);
v___x_427_ = lean_nat_mul(v_size_x27_423_, v___x_426_);
v___x_428_ = lean_unsigned_to_nat(3u);
v___x_429_ = lean_nat_div(v___x_427_, v___x_428_);
lean_dec(v___x_427_);
v___x_430_ = lean_array_get_size(v_buckets_x27_425_);
v___x_431_ = lean_nat_dec_le(v___x_429_, v___x_430_);
lean_dec(v___x_429_);
if (v___x_431_ == 0)
{
lean_object* v_val_432_; lean_object* v___x_434_; 
v_val_432_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1___redArg(v_buckets_x27_425_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 1, v_val_432_);
lean_ctor_set(v___x_404_, 0, v_size_x27_423_);
v___x_434_ = v___x_404_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_size_x27_423_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_val_432_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
return v___x_434_;
}
}
else
{
lean_object* v___x_437_; 
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 1, v_buckets_x27_425_);
lean_ctor_set(v___x_404_, 0, v_size_x27_423_);
v___x_437_ = v___x_404_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v_size_x27_423_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v_buckets_x27_425_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
else
{
lean_object* v___x_439_; lean_object* v_buckets_x27_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_444_; 
lean_inc(v_bkt_420_);
v___x_439_ = lean_box(0);
v_buckets_x27_440_ = lean_array_uset(v_buckets_402_, v___x_419_, v___x_439_);
v___x_441_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2___redArg(v_a_399_, v_b_400_, v_bkt_420_);
v___x_442_ = lean_array_uset(v_buckets_x27_440_, v___x_419_, v___x_441_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 1, v___x_442_);
v___x_444_ = v___x_404_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_size_401_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(lean_object* v_e_453_, uint8_t v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
lean_object* v_t_462_; lean_object* v_b_463_; uint8_t v___y_464_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; lean_object* v___y_480_; uint64_t v___y_481_; lean_object* v_snd_482_; uint64_t v_key_487_; lean_object* v___y_488_; lean_object* v___y_508_; lean_object* v_info_509_; uint8_t v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_524_; uint8_t v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___x_537_; lean_object* v_cache_594_; lean_object* v_buckets_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_537_ = lean_st_ref_get(v_a_455_);
v_cache_594_ = lean_ctor_get(v___x_537_, 0);
lean_inc_ref(v_cache_594_);
lean_dec(v___x_537_);
v_buckets_595_ = lean_ctor_get(v_cache_594_, 1);
v___x_596_ = lean_unsigned_to_nat(0u);
v___x_597_ = lean_array_get_size(v_buckets_595_);
v___x_598_ = lean_nat_dec_lt(v___x_596_, v___x_597_);
if (v___x_598_ == 0)
{
lean_dec_ref(v_cache_594_);
goto v___jp_538_;
}
else
{
lean_object* v___x_599_; 
v___x_599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg(v_cache_594_, v_e_453_);
lean_dec_ref(v_cache_594_);
if (lean_obj_tag(v___x_599_) == 1)
{
lean_object* v_val_600_; uint8_t v_tag_601_; 
lean_dec_ref(v_e_453_);
v_val_600_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_val_600_);
lean_dec_ref_known(v___x_599_, 1);
v_tag_601_ = 0;
struct lean_results_1 _res = {v_val_600_, v_tag_601_};
return _res;
}
else
{
lean_dec(v___x_599_);
goto v___jp_538_;
}
}
v___jp_461_:
{
lean_object* v___y_470_; uint8_t v___y_471_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_t_462_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_object* v___y_472_; uint8_t v___y_473_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_b_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
if (v___y_473_ == 0)
{
uint64_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; uint8_t v_tag_477_; lean_object* v___x_478_; 
v___x_474_ = lean_unbox_uint64(v___y_470_);
lean_dec(v___y_470_);
v___x_475_ = lean_unbox_uint64(v___y_472_);
lean_dec(v___y_472_);
v___x_476_ = lean_uint64_mix_hash(v___x_474_, v___x_475_);
v_tag_477_ = 0;
v___x_478_ = lean_box_uint64(v___x_476_);
struct lean_results_1 _res = {v___x_478_, v_tag_477_};
return _res;
}
else
{
lean_dec(v___y_470_);
struct lean_results_1 _res = {v___y_472_, v___y_473_};
return _res;
}
}
else
{
lean_dec_ref(v_b_463_);
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
v___jp_479_:
{
lean_object* v___x_483_; uint8_t v_tag_484_; lean_object* v___x_485_; 
v___x_483_ = lean_st_ref_put(v___y_480_, v_snd_482_);
v_tag_484_ = 0;
v___x_485_ = lean_box_uint64(v___y_481_);
struct lean_results_1 _res = {v___x_485_, v_tag_484_};
return _res;
}
v___jp_486_:
{
lean_object* v___x_489_; lean_object* v_cache_490_; lean_object* v_keyToExprs_491_; lean_object* v_buckets_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_489_ = lean_st_ref_take(v___y_488_);
v_cache_490_ = lean_ctor_get(v___x_489_, 0);
v_keyToExprs_491_ = lean_ctor_get(v___x_489_, 1);
v_buckets_492_ = lean_ctor_get(v_cache_490_, 1);
v___x_493_ = lean_unsigned_to_nat(0u);
v___x_494_ = lean_array_get_size(v_buckets_492_);
v___x_495_ = lean_nat_dec_lt(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
lean_dec_ref(v_e_453_);
v___y_480_ = v___y_488_;
v___y_481_ = v_key_487_;
v_snd_482_ = v___x_489_;
goto v___jp_479_;
}
else
{
lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_504_; 
lean_inc_ref(v_keyToExprs_491_);
lean_inc_ref(v_cache_490_);
v_isSharedCheck_504_ = !lean_is_exclusive(v___x_489_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; lean_object* v_unused_506_; 
v_unused_505_ = lean_ctor_get(v___x_489_, 1);
lean_dec(v_unused_505_);
v_unused_506_ = lean_ctor_get(v___x_489_, 0);
lean_dec(v_unused_506_);
v___x_497_ = v___x_489_;
v_isShared_498_ = v_isSharedCheck_504_;
goto v_resetjp_496_;
}
else
{
lean_dec(v___x_489_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_504_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_499_ = lean_box_uint64(v_key_487_);
v___x_500_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0___redArg(v_cache_490_, v_e_453_, v___x_499_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 0, v___x_500_);
v___x_502_ = v___x_497_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_keyToExprs_491_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
v___y_480_ = v___y_488_;
v___y_481_ = v_key_487_;
v_snd_482_ = v___x_502_;
goto v___jp_479_;
}
}
}
}
v___jp_507_:
{
lean_object* v___y_516_; uint8_t v___y_517_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v___y_508_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
if (v___y_517_ == 0)
{
lean_object* v___x_518_; lean_object* v___x_519_; uint64_t v___x_520_; lean_object* v___y_521_; uint8_t v___y_522_; 
v___x_518_ = l_Lean_Expr_getAppNumArgs(v_e_453_);
v___x_519_ = lean_unsigned_to_nat(0u);
v___x_520_ = lean_unbox_uint64(v___y_516_);
lean_dec(v___y_516_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg(v___x_518_, v_info_509_, v___x_518_, v_e_453_, v___x_519_, v___x_520_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
lean_dec_ref(v_e_453_);
lean_dec_ref(v_info_509_);
lean_dec(v___x_518_);
struct lean_results_1 _res = {v___y_521_, v___y_522_};
return _res;
}
else
{
lean_dec_ref(v_info_509_);
lean_dec_ref(v_e_453_);
struct lean_results_1 _res = {v___y_516_, v___y_517_};
return _res;
}
}
v___jp_523_:
{
uint8_t v___x_531_; 
v___x_531_ = l_Lean_Expr_hasLooseBVars(v___y_524_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v___x_532_ = lean_box(0);
lean_inc_ref(v___y_524_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v___y_524_, v___x_532_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
v___y_508_ = v___y_524_;
v_info_509_ = v___y_533_;
v___y_510_ = v___y_525_;
v___y_511_ = v___y_526_;
v___y_512_ = v___y_527_;
v___y_513_ = v___y_528_;
v___y_514_ = v___y_529_;
v___y_515_ = v___y_530_;
goto v___jp_507_;
}
else
{
uint8_t v_tag_535_; 
lean_dec_ref(v___y_524_);
lean_dec_ref(v_e_453_);
v_tag_535_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_535_};
return _res;
}
}
else
{
lean_object* v___x_536_; 
v___x_536_ = ((lean_object*)(l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___closed__1));
v___y_508_ = v___y_524_;
v_info_509_ = v___x_536_;
v___y_510_ = v___y_525_;
v___y_511_ = v___y_526_;
v___y_512_ = v___y_527_;
v___y_513_ = v___y_528_;
v___y_514_ = v___y_529_;
v___y_515_ = v___y_530_;
goto v___jp_507_;
}
}
v___jp_538_:
{
switch(lean_ptr_tag(v_e_453_))
{
case 2:
{
lean_object* v___y_539_; uint8_t v___y_540_; 
lean_inc_ref(v_e_453_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(v_e_453_, v_a_457_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
uint8_t v___x_541_; 
v___x_541_ = lean_expr_eqv(v___y_539_, v_e_453_);
if (v___x_541_ == 0)
{
lean_object* v___y_542_; uint8_t v___y_543_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v___y_539_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_542_ = _res.v0;
v___y_543_ = _res.v1;
}
if (v___y_543_ == 0)
{
uint64_t v___x_544_; 
v___x_544_ = lean_unbox_uint64(v___y_542_);
lean_dec(v___y_542_);
v_key_487_ = v___x_544_;
v___y_488_ = v_a_455_;
goto v___jp_486_;
}
else
{
lean_dec_ref_known(v_e_453_, 1);
struct lean_results_1 _res = {v___y_542_, v___y_543_};
return _res;
}
}
else
{
uint64_t v___x_545_; uint8_t v_tag_546_; lean_object* v___x_547_; 
lean_dec(v___y_539_);
v___x_545_ = l_Lean_Expr_hash(v_e_453_);
lean_dec_ref_known(v_e_453_, 1);
v_tag_546_ = 0;
v___x_547_ = lean_box_uint64(v___x_545_);
struct lean_results_1 _res = {v___x_547_, v_tag_546_};
return _res;
}
}
else
{
uint8_t v_tag_548_; 
lean_dec_ref_known(v_e_453_, 1);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_548_};
return _res;
}
}
case 4:
{
lean_object* v_declName_549_; 
v_declName_549_ = lean_ctor_get(v_e_453_, 0);
lean_inc(v_declName_549_);
lean_dec_ref_known(v_e_453_, 2);
if (lean_obj_tag(v_declName_549_) == 0)
{
uint8_t v_tag_550_; lean_object* v___x_551_; 
v_tag_550_ = 0;
v___x_551_ = ((lean_object*)(l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed__const__1));
struct lean_results_1 _res = {v___x_551_, v_tag_550_};
return _res;
}
else
{
uint64_t v_hash_552_; uint8_t v_tag_553_; lean_object* v___x_554_; 
v_hash_552_ = lean_ctor_get_uint64(v_declName_549_, sizeof(void*)*2);
lean_dec(v_declName_549_);
v_tag_553_ = 0;
v___x_554_ = lean_box_uint64(v_hash_552_);
struct lean_results_1 _res = {v___x_554_, v_tag_553_};
return _res;
}
}
case 5:
{
lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_555_ = l_Lean_Expr_getAppFn(v_e_453_);
v___x_556_ = l_Lean_Expr_isMVar(v___x_555_);
if (v___x_556_ == 0)
{
v___y_524_ = v___x_555_;
v___y_525_ = v_a_454_;
v___y_526_ = v_a_455_;
v___y_527_ = v_a_456_;
v___y_528_ = v_a_457_;
v___y_529_ = v_a_458_;
v___y_530_ = v_a_459_;
goto v___jp_523_;
}
else
{
lean_object* v___y_557_; uint8_t v___y_558_; 
lean_inc_ref(v_e_453_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__1___redArg(v_e_453_, v_a_457_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
uint8_t v___x_559_; 
v___x_559_ = lean_expr_eqv(v___y_557_, v_e_453_);
if (v___x_559_ == 0)
{
lean_dec_ref_known(v_e_453_, 2);
lean_dec_ref(v___x_555_);
v_e_453_ = v___y_557_;
goto _start;
}
else
{
lean_dec(v___y_557_);
v___y_524_ = v___x_555_;
v___y_525_ = v_a_454_;
v___y_526_ = v_a_455_;
v___y_527_ = v_a_456_;
v___y_528_ = v_a_457_;
v___y_529_ = v_a_458_;
v___y_530_ = v_a_459_;
goto v___jp_523_;
}
}
else
{
uint8_t v_tag_562_; 
lean_dec_ref_known(v_e_453_, 2);
lean_dec_ref(v___x_555_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___y_557_, v_tag_562_};
return _res;
}
}
}
case 6:
{
lean_object* v_binderType_563_; lean_object* v_body_564_; 
v_binderType_563_ = lean_ctor_get(v_e_453_, 1);
lean_inc_ref(v_binderType_563_);
v_body_564_ = lean_ctor_get(v_e_453_, 2);
lean_inc_ref(v_body_564_);
lean_dec_ref_known(v_e_453_, 3);
v_t_462_ = v_binderType_563_;
v_b_463_ = v_body_564_;
v___y_464_ = v_a_454_;
v___y_465_ = v_a_455_;
v___y_466_ = v_a_456_;
v___y_467_ = v_a_457_;
v___y_468_ = v_a_458_;
v___y_469_ = v_a_459_;
goto v___jp_461_;
}
case 7:
{
lean_object* v_binderType_565_; lean_object* v_body_566_; 
v_binderType_565_ = lean_ctor_get(v_e_453_, 1);
lean_inc_ref(v_binderType_565_);
v_body_566_ = lean_ctor_get(v_e_453_, 2);
lean_inc_ref(v_body_566_);
lean_dec_ref_known(v_e_453_, 3);
v_t_462_ = v_binderType_565_;
v_b_463_ = v_body_566_;
v___y_464_ = v_a_454_;
v___y_465_ = v_a_455_;
v___y_466_ = v_a_456_;
v___y_467_ = v_a_457_;
v___y_468_ = v_a_458_;
v___y_469_ = v_a_459_;
goto v___jp_461_;
}
case 8:
{
lean_object* v_value_567_; lean_object* v_body_568_; lean_object* v___y_569_; uint8_t v___y_570_; 
v_value_567_ = lean_ctor_get(v_e_453_, 2);
lean_inc_ref(v_value_567_);
v_body_568_ = lean_ctor_get(v_e_453_, 3);
lean_inc_ref(v_body_568_);
lean_dec_ref_known(v_e_453_, 4);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_value_567_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___y_571_; uint8_t v___y_572_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_body_568_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
uint64_t v___x_573_; uint64_t v___x_574_; uint64_t v___x_575_; uint8_t v_tag_576_; lean_object* v___x_577_; 
v___x_573_ = lean_unbox_uint64(v___y_569_);
lean_dec(v___y_569_);
v___x_574_ = lean_unbox_uint64(v___y_571_);
lean_dec(v___y_571_);
v___x_575_ = lean_uint64_mix_hash(v___x_573_, v___x_574_);
v_tag_576_ = 0;
v___x_577_ = lean_box_uint64(v___x_575_);
struct lean_results_1 _res = {v___x_577_, v_tag_576_};
return _res;
}
else
{
lean_dec(v___y_569_);
struct lean_results_1 _res = {v___y_571_, v___y_572_};
return _res;
}
}
else
{
lean_dec_ref(v_body_568_);
struct lean_results_1 _res = {v___y_569_, v___y_570_};
return _res;
}
}
case 10:
{
lean_object* v_expr_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
v_expr_578_ = lean_ctor_get(v_e_453_, 1);
lean_inc_ref(v_expr_578_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_expr_578_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
uint64_t v___x_581_; 
v___x_581_ = lean_unbox_uint64(v___y_579_);
lean_dec(v___y_579_);
v_key_487_ = v___x_581_;
v___y_488_ = v_a_455_;
goto v___jp_486_;
}
else
{
lean_dec_ref_known(v_e_453_, 2);
struct lean_results_1 _res = {v___y_579_, v___y_580_};
return _res;
}
}
case 11:
{
lean_object* v_idx_582_; lean_object* v_struct_583_; lean_object* v___y_584_; uint8_t v___y_585_; 
v_idx_582_ = lean_ctor_get(v_e_453_, 1);
lean_inc(v_idx_582_);
v_struct_583_ = lean_ctor_get(v_e_453_, 2);
lean_inc_ref(v_struct_583_);
lean_dec_ref_known(v_e_453_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_struct_583_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_584_ = _res.v0;
v___y_585_ = _res.v1;
}
if (v___y_585_ == 0)
{
uint64_t v___x_586_; uint64_t v___x_587_; uint64_t v___x_588_; uint8_t v_tag_589_; lean_object* v___x_590_; 
v___x_586_ = lean_uint64_of_nat(v_idx_582_);
lean_dec(v_idx_582_);
v___x_587_ = lean_unbox_uint64(v___y_584_);
lean_dec(v___y_584_);
v___x_588_ = lean_uint64_mix_hash(v___x_586_, v___x_587_);
v_tag_589_ = 0;
v___x_590_ = lean_box_uint64(v___x_588_);
struct lean_results_1 _res = {v___x_590_, v_tag_589_};
return _res;
}
else
{
lean_dec(v_idx_582_);
struct lean_results_1 _res = {v___y_584_, v___y_585_};
return _res;
}
}
default: 
{
uint64_t v___x_591_; uint8_t v_tag_592_; lean_object* v___x_593_; 
v___x_591_ = l_Lean_Expr_hash(v_e_453_);
lean_dec_ref(v_e_453_);
v_tag_592_ = 0;
v___x_593_ = lean_box_uint64(v___x_591_);
struct lean_results_1 _res = {v___x_593_, v_tag_592_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg(lean_object* v_upperBound_602_, lean_object* v_info_603_, lean_object* v___x_604_, lean_object* v_e_605_, lean_object* v_a_606_, uint64_t v_b_607_, uint8_t v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
uint64_t v_a_616_; uint8_t v___x_621_; 
v___x_621_ = lean_nat_dec_lt(v_a_606_, v_upperBound_602_);
if (v___x_621_ == 0)
{
uint8_t v_tag_622_; lean_object* v___x_623_; 
lean_dec(v_a_606_);
v_tag_622_ = 0;
v___x_623_ = lean_box_uint64(v_b_607_);
struct lean_results_1 _res = {v___x_623_, v_tag_622_};
return _res;
}
else
{
lean_object* v_paramInfo_624_; lean_object* v___x_625_; uint8_t v___x_626_; 
v_paramInfo_624_ = lean_ctor_get(v_info_603_, 0);
v___x_625_ = lean_array_get_size(v_paramInfo_624_);
v___x_626_ = lean_nat_dec_lt(v_a_606_, v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___y_631_; uint8_t v___y_632_; 
v___x_627_ = lean_nat_sub(v___x_604_, v_a_606_);
v___x_628_ = lean_unsigned_to_nat(1u);
v___x_629_ = lean_nat_sub(v___x_627_, v___x_628_);
lean_dec(v___x_627_);
v___x_630_ = l_Lean_Expr_getRevArg_x21(v_e_605_, v___x_629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v___x_630_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
v___y_631_ = _res.v0;
v___y_632_ = _res.v1;
}
if (v___y_632_ == 0)
{
uint64_t v___x_633_; uint64_t v___x_634_; 
v___x_633_ = lean_unbox_uint64(v___y_631_);
lean_dec(v___y_631_);
v___x_634_ = lean_uint64_mix_hash(v_b_607_, v___x_633_);
v_a_616_ = v___x_634_;
goto v___jp_615_;
}
else
{
lean_dec(v_a_606_);
struct lean_results_1 _res = {v___y_631_, v___y_632_};
return _res;
}
}
else
{
lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_635_ = lean_array_fget_borrowed(v_paramInfo_624_, v_a_606_);
v___x_636_ = l_Lean_Meta_ParamInfo_isExplicit(v___x_635_);
if (v___x_636_ == 0)
{
v_a_616_ = v_b_607_;
goto v___jp_615_;
}
else
{
uint8_t v_isProp_637_; 
v_isProp_637_ = lean_ctor_get_uint8(v___x_635_, sizeof(void*)*1 + 2);
if (v_isProp_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___y_642_; uint8_t v___y_643_; 
v___x_638_ = lean_nat_sub(v___x_604_, v_a_606_);
v___x_639_ = lean_unsigned_to_nat(1u);
v___x_640_ = lean_nat_sub(v___x_638_, v___x_639_);
lean_dec(v___x_638_);
v___x_641_ = l_Lean_Expr_getRevArg_x21(v_e_605_, v___x_640_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v___x_641_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
if (v___y_643_ == 0)
{
uint64_t v___x_644_; uint64_t v___x_645_; 
v___x_644_ = lean_unbox_uint64(v___y_642_);
lean_dec(v___y_642_);
v___x_645_ = lean_uint64_mix_hash(v_b_607_, v___x_644_);
v_a_616_ = v___x_645_;
goto v___jp_615_;
}
else
{
lean_dec(v_a_606_);
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
}
else
{
v_a_616_ = v_b_607_;
goto v___jp_615_;
}
}
}
}
v___jp_615_:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_unsigned_to_nat(1u);
v___x_618_ = lean_nat_add(v_a_606_, v___x_617_);
lean_dec(v_a_606_);
v_a_606_ = v___x_618_;
v_b_607_ = v_a_616_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg___boxed(lean_object* v_upperBound_646_, lean_object* v_info_647_, lean_object* v___x_648_, lean_object* v_e_649_, lean_object* v_a_650_, lean_object* v_b_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
uint64_t v_b_boxed_659_; uint8_t v___y_11493__boxed_660_; lean_object* v_res_661_; 
v_b_boxed_659_ = lean_unbox_uint64(v_b_651_);
lean_dec_ref(v_b_651_);
v___y_11493__boxed_660_ = lean_unbox(v___y_652_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg(v_upperBound_646_, v_info_647_, v___x_648_, v_e_649_, v_a_650_, v_b_boxed_659_, v___y_11493__boxed_660_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v_e_649_);
lean_dec(v___x_648_);
lean_dec_ref(v_info_647_);
lean_dec(v_upperBound_646_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey___boxed(lean_object* v_e_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
uint8_t v_a_boxed_670_; lean_object* v_res_671_; 
v_a_boxed_670_ = lean_unbox(v_a_663_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_e_662_, v_a_boxed_670_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
v_res_671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_671_, 0, _res.v0);
}
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
lean_dec(v_a_664_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0(lean_object* v_00_u03b2_672_, lean_object* v_m_673_, lean_object* v_a_674_, lean_object* v_b_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0___redArg(v_m_673_, v_a_674_, v_b_675_);
return v___x_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2(lean_object* v_upperBound_677_, lean_object* v_info_678_, lean_object* v___x_679_, lean_object* v_e_680_, lean_object* v_inst_681_, lean_object* v_R_682_, lean_object* v_a_683_, uint64_t v_b_684_, lean_object* v_c_685_, uint8_t v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___redArg(v_upperBound_677_, v_info_678_, v___x_679_, v_e_680_, v_a_683_, v_b_684_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2___boxed(lean_object* v_upperBound_695_, lean_object* v_info_696_, lean_object* v___x_697_, lean_object* v_e_698_, lean_object* v_inst_699_, lean_object* v_R_700_, lean_object* v_a_701_, lean_object* v_b_702_, lean_object* v_c_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
uint64_t v_b_boxed_711_; uint8_t v___y_11879__boxed_712_; lean_object* v_res_713_; 
v_b_boxed_711_ = lean_unbox_uint64(v_b_702_);
lean_dec_ref(v_b_702_);
v___y_11879__boxed_712_ = lean_unbox(v___y_704_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__2(v_upperBound_695_, v_info_696_, v___x_697_, v_e_698_, v_inst_699_, v_R_700_, v_a_701_, v_b_boxed_711_, v_c_703_, v___y_11879__boxed_712_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v_e_698_);
lean_dec(v___x_697_);
lean_dec_ref(v_info_696_);
lean_dec(v_upperBound_695_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3(lean_object* v_00_u03b2_714_, lean_object* v_m_715_, lean_object* v_a_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___redArg(v_m_715_, v_a_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3___boxed(lean_object* v_00_u03b2_718_, lean_object* v_m_719_, lean_object* v_a_720_){
_start:
{
lean_object* v_res_721_; 
v_res_721_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3(v_00_u03b2_718_, v_m_719_, v_a_720_);
lean_dec_ref(v_a_720_);
lean_dec_ref(v_m_719_);
return v_res_721_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0(lean_object* v_00_u03b2_722_, lean_object* v_a_723_, lean_object* v_x_724_){
_start:
{
uint8_t v___x_725_; 
v___x_725_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___redArg(v_a_723_, v_x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0___boxed(lean_object* v_00_u03b2_726_, lean_object* v_a_727_, lean_object* v_x_728_){
_start:
{
uint8_t v_res_729_; lean_object* v_r_730_; 
v_res_729_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__0(v_00_u03b2_726_, v_a_727_, v_x_728_);
lean_dec(v_x_728_);
lean_dec_ref(v_a_727_);
v_r_730_ = lean_box(v_res_729_);
return v_r_730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1(lean_object* v_00_u03b2_731_, lean_object* v_data_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1___redArg(v_data_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2(lean_object* v_00_u03b2_734_, lean_object* v_a_735_, lean_object* v_b_736_, lean_object* v_x_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__2___redArg(v_a_735_, v_b_736_, v_x_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6(lean_object* v_00_u03b2_739_, lean_object* v_a_740_, lean_object* v_x_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___redArg(v_a_740_, v_x_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6___boxed(lean_object* v_00_u03b2_743_, lean_object* v_a_744_, lean_object* v_x_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__3_spec__6(v_00_u03b2_743_, v_a_744_, v_x_745_);
lean_dec(v_x_745_);
lean_dec_ref(v_a_744_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_747_, lean_object* v_i_748_, lean_object* v_source_749_, lean_object* v_target_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3___redArg(v_i_748_, v_source_749_, v_target_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_752_, lean_object* v_x_753_, lean_object* v_x_754_){
_start:
{
lean_object* v___x_755_; 
v___x_755_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey_spec__0_spec__1_spec__3_spec__6___redArg(v_x_753_, v_x_754_);
return v___x_755_;
}
}
static lean_object* _init_l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0(void){
_start:
{
lean_object* v___x_756_; lean_object* v___f_757_; 
v___x_756_ = lean_alloc_closure((void*)(l_instDecidableEqUInt64___boxed), 2, 0);
v___f_757_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_757_, 0, v___x_756_);
return v___f_757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1(uint64_t v_k_759_, lean_object* v_____do__lift_760_){
_start:
{
lean_object* v_keyToExprs_761_; lean_object* v___f_762_; lean_object* v___f_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v_keyToExprs_761_ = lean_ctor_get(v_____do__lift_760_, 1);
v___f_762_ = lean_obj_once(&l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0, &l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0_once, _init_l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__0);
v___f_763_ = ((lean_object*)(l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___closed__1));
v___x_764_ = lean_box_uint64(v_k_759_);
v___x_765_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_762_, v___f_763_, v_keyToExprs_761_, v___x_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1___boxed(lean_object* v_k_766_, lean_object* v_____do__lift_767_){
_start:
{
uint64_t v_k_boxed_768_; lean_object* v_res_769_; 
v_k_boxed_768_ = lean_unbox_uint64(v_k_766_);
lean_dec_ref(v_k_766_);
v_res_769_ = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_canon_unsafe__1(v_k_boxed_768_, v_____do__lift_767_);
lean_dec_ref(v_____do__lift_767_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg(uint64_t v_a_770_, lean_object* v_x_771_){
_start:
{
if (!lean_is_scalar(v_x_771_))
{
lean_object* v_key_773_; lean_object* v_value_774_; lean_object* v_tail_775_; uint64_t v___x_776_; uint8_t v___x_777_; 
v_key_773_ = lean_ctor_get(v_x_771_, 0);
v_value_774_ = lean_ctor_get(v_x_771_, 1);
v_tail_775_ = lean_ctor_get(v_x_771_, 2);
v___x_776_ = lean_unbox_uint64(v_key_773_);
v___x_777_ = lean_uint64_dec_eq(v___x_776_, v_a_770_);
if (v___x_777_ == 0)
{
v_x_771_ = v_tail_775_;
goto _start;
}
else
{
lean_object* v___x_779_; 
lean_inc(v_value_774_);
v___x_779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_779_, 0, v_value_774_);
return v___x_779_;
}
}
else
{
lean_object* v___x_772_; 
v___x_772_ = lean_box(0);
return v___x_772_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg___boxed(lean_object* v_a_780_, lean_object* v_x_781_){
_start:
{
uint64_t v_a_boxed_782_; lean_object* v_res_783_; 
v_a_boxed_782_ = lean_unbox_uint64(v_a_780_);
lean_dec_ref(v_a_780_);
v_res_783_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg(v_a_boxed_782_, v_x_781_);
lean_dec(v_x_781_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg(lean_object* v_m_784_, uint64_t v_a_785_){
_start:
{
lean_object* v_buckets_786_; lean_object* v___x_787_; uint64_t v___x_788_; uint64_t v___x_789_; uint64_t v_fold_790_; uint64_t v___x_791_; uint64_t v___x_792_; uint64_t v___x_793_; size_t v___x_794_; size_t v___x_795_; size_t v___x_796_; size_t v___x_797_; size_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v_buckets_786_ = lean_ctor_get(v_m_784_, 1);
v___x_787_ = lean_array_get_size(v_buckets_786_);
v___x_788_ = 32ULL;
v___x_789_ = lean_uint64_shift_right(v_a_785_, v___x_788_);
v_fold_790_ = lean_uint64_xor(v_a_785_, v___x_789_);
v___x_791_ = 16ULL;
v___x_792_ = lean_uint64_shift_right(v_fold_790_, v___x_791_);
v___x_793_ = lean_uint64_xor(v_fold_790_, v___x_792_);
v___x_794_ = lean_uint64_to_usize(v___x_793_);
v___x_795_ = lean_usize_of_nat(v___x_787_);
v___x_796_ = ((size_t)1ULL);
v___x_797_ = lean_usize_sub(v___x_795_, v___x_796_);
v___x_798_ = lean_usize_land(v___x_794_, v___x_797_);
v___x_799_ = lean_array_uget_borrowed(v_buckets_786_, v___x_798_);
v___x_800_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg(v_a_785_, v___x_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg___boxed(lean_object* v_m_801_, lean_object* v_a_802_){
_start:
{
uint64_t v_a_boxed_803_; lean_object* v_res_804_; 
v_a_boxed_803_ = lean_unbox_uint64(v_a_802_);
lean_dec_ref(v_a_802_);
v_res_804_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg(v_m_801_, v_a_boxed_803_);
lean_dec_ref(v_m_801_);
return v_res_804_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg(uint64_t v_a_805_, lean_object* v_x_806_){
_start:
{
if (!lean_is_scalar(v_x_806_))
{
lean_object* v_key_808_; lean_object* v_tail_809_; uint64_t v___x_810_; uint8_t v___x_811_; 
v_key_808_ = lean_ctor_get(v_x_806_, 0);
v_tail_809_ = lean_ctor_get(v_x_806_, 2);
v___x_810_ = lean_unbox_uint64(v_key_808_);
v___x_811_ = lean_uint64_dec_eq(v___x_810_, v_a_805_);
if (v___x_811_ == 0)
{
v_x_806_ = v_tail_809_;
goto _start;
}
else
{
return v___x_811_;
}
}
else
{
uint8_t v___x_807_; 
v___x_807_ = 0;
return v___x_807_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg___boxed(lean_object* v_a_813_, lean_object* v_x_814_){
_start:
{
uint64_t v_a_boxed_815_; uint8_t v_res_816_; lean_object* v_r_817_; 
v_a_boxed_815_ = lean_unbox_uint64(v_a_813_);
lean_dec_ref(v_a_813_);
v_res_816_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg(v_a_boxed_815_, v_x_814_);
lean_dec(v_x_814_);
v_r_817_ = lean_box(v_res_816_);
return v_r_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(uint64_t v_a_818_, lean_object* v_b_819_, lean_object* v_x_820_){
_start:
{
if (!lean_is_scalar(v_x_820_))
{
lean_object* v_key_821_; lean_object* v_value_822_; lean_object* v_tail_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_837_; 
v_key_821_ = lean_ctor_get(v_x_820_, 0);
v_value_822_ = lean_ctor_get(v_x_820_, 1);
v_tail_823_ = lean_ctor_get(v_x_820_, 2);
v_isSharedCheck_837_ = !lean_is_exclusive(v_x_820_);
if (v_isSharedCheck_837_ == 0)
{
v___x_825_ = v_x_820_;
v_isShared_826_ = v_isSharedCheck_837_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_tail_823_);
lean_inc(v_value_822_);
lean_inc(v_key_821_);
lean_dec(v_x_820_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_837_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
uint64_t v___x_827_; uint8_t v___x_828_; 
v___x_827_ = lean_unbox_uint64(v_key_821_);
v___x_828_ = lean_uint64_dec_eq(v___x_827_, v_a_818_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_831_; 
v___x_829_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(v_a_818_, v_b_819_, v_tail_823_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 2, v___x_829_);
v___x_831_ = v___x_825_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_key_821_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_value_822_);
lean_ctor_set(v_reuseFailAlloc_832_, 2, v___x_829_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
else
{
lean_object* v___x_833_; lean_object* v___x_835_; 
lean_dec(v_value_822_);
lean_dec(v_key_821_);
v___x_833_ = lean_box_uint64(v_a_818_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v_b_819_);
lean_ctor_set(v___x_825_, 0, v___x_833_);
v___x_835_ = v___x_825_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_b_819_);
lean_ctor_set(v_reuseFailAlloc_836_, 2, v_tail_823_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
}
}
else
{
lean_dec(v_b_819_);
return v_x_820_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg___boxed(lean_object* v_a_838_, lean_object* v_b_839_, lean_object* v_x_840_){
_start:
{
uint64_t v_a_boxed_841_; lean_object* v_res_842_; 
v_a_boxed_841_ = lean_unbox_uint64(v_a_838_);
lean_dec_ref(v_a_838_);
v_res_842_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(v_a_boxed_841_, v_b_839_, v_x_840_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_x_843_, lean_object* v_x_844_){
_start:
{
if (!lean_is_scalar(v_x_844_))
{
lean_object* v_key_845_; lean_object* v_value_846_; lean_object* v_tail_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_871_; 
v_key_845_ = lean_ctor_get(v_x_844_, 0);
v_value_846_ = lean_ctor_get(v_x_844_, 1);
v_tail_847_ = lean_ctor_get(v_x_844_, 2);
v_isSharedCheck_871_ = !lean_is_exclusive(v_x_844_);
if (v_isSharedCheck_871_ == 0)
{
v___x_849_ = v_x_844_;
v_isShared_850_ = v_isSharedCheck_871_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_tail_847_);
lean_inc(v_value_846_);
lean_inc(v_key_845_);
lean_dec(v_x_844_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_871_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; uint64_t v___x_855_; uint64_t v_fold_856_; uint64_t v___x_857_; uint64_t v___x_858_; uint64_t v___x_859_; size_t v___x_860_; size_t v___x_861_; size_t v___x_862_; size_t v___x_863_; size_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_851_ = lean_array_get_size(v_x_843_);
v___x_852_ = 32ULL;
v___x_853_ = lean_unbox_uint64(v_key_845_);
v___x_854_ = lean_uint64_shift_right(v___x_853_, v___x_852_);
v___x_855_ = lean_unbox_uint64(v_key_845_);
v_fold_856_ = lean_uint64_xor(v___x_855_, v___x_854_);
v___x_857_ = 16ULL;
v___x_858_ = lean_uint64_shift_right(v_fold_856_, v___x_857_);
v___x_859_ = lean_uint64_xor(v_fold_856_, v___x_858_);
v___x_860_ = lean_uint64_to_usize(v___x_859_);
v___x_861_ = lean_usize_of_nat(v___x_851_);
v___x_862_ = ((size_t)1ULL);
v___x_863_ = lean_usize_sub(v___x_861_, v___x_862_);
v___x_864_ = lean_usize_land(v___x_860_, v___x_863_);
v___x_865_ = lean_array_uget_borrowed(v_x_843_, v___x_864_);
lean_inc(v___x_865_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 2, v___x_865_);
v___x_867_ = v___x_849_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_key_845_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v_value_846_);
lean_ctor_set(v_reuseFailAlloc_870_, 2, v___x_865_);
v___x_867_ = v_reuseFailAlloc_870_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
lean_object* v___x_868_; 
v___x_868_ = lean_array_uset(v_x_843_, v___x_864_, v___x_867_);
v_x_843_ = v___x_868_;
v_x_844_ = v_tail_847_;
goto _start;
}
}
}
else
{
return v_x_843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5___redArg(lean_object* v_i_872_, lean_object* v_source_873_, lean_object* v_target_874_){
_start:
{
lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_875_ = lean_array_get_size(v_source_873_);
v___x_876_ = lean_nat_dec_lt(v_i_872_, v___x_875_);
if (v___x_876_ == 0)
{
lean_dec_ref(v_source_873_);
lean_dec(v_i_872_);
return v_target_874_;
}
else
{
lean_object* v_xs_877_; lean_object* v_es_878_; lean_object* v___x_879_; lean_object* v_source_880_; lean_object* v_target_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v_xs_877_ = lean_ensure_exclusive_array(v_source_873_);
v_es_878_ = lean_array_fget_borrowed(v_xs_877_, v_i_872_);
v___x_879_ = lean_box(0);
v_source_880_ = lean_array_fset_exclusive_no_dec(v_xs_877_, v_i_872_, v___x_879_);
v_target_881_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6___redArg(v_target_874_, v_es_878_);
v___x_882_ = lean_unsigned_to_nat(1u);
v___x_883_ = lean_nat_add(v_i_872_, v___x_882_);
lean_dec(v_i_872_);
v_i_872_ = v___x_883_;
v_source_873_ = v_source_880_;
v_target_874_ = v_target_881_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4___redArg(lean_object* v_data_885_){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v_nbuckets_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_886_ = lean_array_get_size(v_data_885_);
v___x_887_ = lean_unsigned_to_nat(2u);
v_nbuckets_888_ = lean_nat_mul(v___x_886_, v___x_887_);
v___x_889_ = lean_unsigned_to_nat(0u);
v___x_890_ = lean_box(0);
v___x_891_ = lean_mk_array(v_nbuckets_888_, v___x_890_);
v___x_892_ = lean_array_propagate_mark(v_data_885_, v___x_891_);
v___x_893_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5___redArg(v___x_889_, v_data_885_, v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(lean_object* v_m_894_, uint64_t v_a_895_, lean_object* v_b_896_){
_start:
{
lean_object* v_size_897_; lean_object* v_buckets_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_941_; 
v_size_897_ = lean_ctor_get(v_m_894_, 0);
v_buckets_898_ = lean_ctor_get(v_m_894_, 1);
v_isSharedCheck_941_ = !lean_is_exclusive(v_m_894_);
if (v_isSharedCheck_941_ == 0)
{
v___x_900_ = v_m_894_;
v_isShared_901_ = v_isSharedCheck_941_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_buckets_898_);
lean_inc(v_size_897_);
lean_dec(v_m_894_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_941_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; uint64_t v_fold_905_; uint64_t v___x_906_; uint64_t v___x_907_; uint64_t v___x_908_; size_t v___x_909_; size_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; lean_object* v_bkt_914_; uint8_t v___x_915_; 
v___x_902_ = lean_array_get_size(v_buckets_898_);
v___x_903_ = 32ULL;
v___x_904_ = lean_uint64_shift_right(v_a_895_, v___x_903_);
v_fold_905_ = lean_uint64_xor(v_a_895_, v___x_904_);
v___x_906_ = 16ULL;
v___x_907_ = lean_uint64_shift_right(v_fold_905_, v___x_906_);
v___x_908_ = lean_uint64_xor(v_fold_905_, v___x_907_);
v___x_909_ = lean_uint64_to_usize(v___x_908_);
v___x_910_ = lean_usize_of_nat(v___x_902_);
v___x_911_ = ((size_t)1ULL);
v___x_912_ = lean_usize_sub(v___x_910_, v___x_911_);
v___x_913_ = lean_usize_land(v___x_909_, v___x_912_);
v_bkt_914_ = lean_array_uget_borrowed(v_buckets_898_, v___x_913_);
v___x_915_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg(v_a_895_, v_bkt_914_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; lean_object* v_size_x27_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v_buckets_x27_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; uint8_t v___x_926_; 
v___x_916_ = lean_unsigned_to_nat(1u);
v_size_x27_917_ = lean_nat_add(v_size_897_, v___x_916_);
lean_dec(v_size_897_);
v___x_918_ = lean_box_uint64(v_a_895_);
lean_inc(v_bkt_914_);
v___x_919_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v_b_896_);
lean_ctor_set(v___x_919_, 2, v_bkt_914_);
v_buckets_x27_920_ = lean_array_uset(v_buckets_898_, v___x_913_, v___x_919_);
v___x_921_ = lean_unsigned_to_nat(4u);
v___x_922_ = lean_nat_mul(v_size_x27_917_, v___x_921_);
v___x_923_ = lean_unsigned_to_nat(3u);
v___x_924_ = lean_nat_div(v___x_922_, v___x_923_);
lean_dec(v___x_922_);
v___x_925_ = lean_array_get_size(v_buckets_x27_920_);
v___x_926_ = lean_nat_dec_le(v___x_924_, v___x_925_);
lean_dec(v___x_924_);
if (v___x_926_ == 0)
{
lean_object* v_val_927_; lean_object* v___x_929_; 
v_val_927_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4___redArg(v_buckets_x27_920_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v_val_927_);
lean_ctor_set(v___x_900_, 0, v_size_x27_917_);
v___x_929_ = v___x_900_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_size_x27_917_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_val_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
else
{
lean_object* v___x_932_; 
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v_buckets_x27_920_);
lean_ctor_set(v___x_900_, 0, v_size_x27_917_);
v___x_932_ = v___x_900_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_size_x27_917_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_buckets_x27_920_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
else
{
lean_object* v___x_934_; lean_object* v_buckets_x27_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
lean_inc(v_bkt_914_);
v___x_934_ = lean_box(0);
v_buckets_x27_935_ = lean_array_uset(v_buckets_898_, v___x_913_, v___x_934_);
v___x_936_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(v_a_895_, v_b_896_, v_bkt_914_);
v___x_937_ = lean_array_uset(v_buckets_x27_935_, v___x_913_, v___x_936_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v___x_937_);
v___x_939_ = v___x_900_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_size_897_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg___boxed(lean_object* v_m_942_, lean_object* v_a_943_, lean_object* v_b_944_){
_start:
{
uint64_t v_a_boxed_945_; lean_object* v_res_946_; 
v_a_boxed_945_ = lean_unbox_uint64(v_a_943_);
lean_dec_ref(v_a_943_);
v_res_946_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(v_m_942_, v_a_boxed_945_, v_b_944_);
return v_res_946_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(lean_object* v_e_950_, lean_object* v_as_x27_951_, lean_object* v_b_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
if (!lean_is_scalar(v_as_x27_951_))
{
lean_object* v_head_959_; lean_object* v_tail_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___y_963_; uint8_t v___y_964_; 
lean_dec_ref(v_b_952_);
v_head_959_ = lean_ctor_get(v_as_x27_951_, 0);
v_tail_960_ = lean_ctor_get(v_as_x27_951_, 1);
v___x_961_ = lean_box(0);
v___x_962_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___closed__0));
lean_inc(v_head_959_);
lean_inc_ref(v_e_950_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_950_, v_head_959_, v___y_953_, v___y_954_, v___y_955_, v___y_956_);
v___y_963_ = _res.v0;
v___y_964_ = _res.v1;
}
if (v___y_964_ == 0)
{
uint8_t v___x_965_; 
v___x_965_ = lean_unbox(v___y_963_);
lean_dec(v___y_963_);
if (v___x_965_ == 0)
{
v_as_x27_951_ = v_tail_960_;
v_b_952_ = v___x_962_;
goto _start;
}
else
{
lean_object* v___x_968_; lean_object* v___x_969_; uint8_t v_tag_970_; 
lean_dec_ref(v_e_950_);
lean_inc(v_head_959_);
v___x_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_968_, 0, v_head_959_);
v___x_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v___x_961_);
v_tag_970_ = 0;
struct lean_results_1 _res = {v___x_969_, v_tag_970_};
return _res;
}
}
else
{
uint8_t v_tag_971_; 
lean_dec_ref(v_e_950_);
v_tag_971_ = 1;
struct lean_results_1 _res = {v___y_963_, v_tag_971_};
return _res;
}
}
else
{
uint8_t v_tag_958_; 
lean_dec_ref(v_e_950_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v_b_952_, v_tag_958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___boxed(lean_object* v_e_972_, lean_object* v_as_x27_973_, lean_object* v_b_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
lean_object* v_res_980_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(v_e_972_, v_as_x27_973_, v_b_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v_res_980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_980_, 0, _res.v0);
}
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v_as_x27_973_);
return v_res_980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Canonicalizer_canon(lean_object* v_e_981_, uint8_t v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_){
_start:
{
lean_object* v___y_989_; uint8_t v___y_990_; 
lean_inc_ref(v_e_981_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Canonicalizer_0__Lean_Meta_Canonicalizer_mkKey(v_e_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
lean_object* v___x_991_; lean_object* v_keyToExprs_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1090_; 
v___x_991_ = lean_st_ref_get(v_a_983_);
v_keyToExprs_992_ = lean_ctor_get(v___x_991_, 1);
v_isSharedCheck_1090_ = !lean_is_exclusive(v___x_991_);
if (v_isSharedCheck_1090_ == 0)
{
lean_object* v_unused_1091_; 
v_unused_1091_ = lean_ctor_get(v___x_991_, 0);
lean_dec(v_unused_1091_);
v___x_994_ = v___x_991_;
v_isShared_995_ = v_isSharedCheck_1090_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_keyToExprs_992_);
lean_dec(v___x_991_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1090_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
uint64_t v___x_996_; lean_object* v___x_997_; 
v___x_996_ = lean_unbox_uint64(v___y_989_);
v___x_997_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg(v_keyToExprs_992_, v___x_996_);
lean_dec_ref(v_keyToExprs_992_);
if (lean_obj_tag(v___x_997_) == 1)
{
lean_object* v_val_998_; lean_object* v___x_999_; uint8_t v_transparency_1000_; lean_object* v___x_1001_; uint8_t v___x_1002_; 
lean_del_object(v___x_994_);
v_val_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v___x_997_, 1);
v___x_999_ = l_Lean_Meta_Context_config(v_a_984_);
v_transparency_1000_ = lean_ctor_get_uint8(v___x_999_, 9);
lean_dec_ref(v___x_999_);
v___x_1001_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg___closed__0));
v___x_1002_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1000_, v_a_982_);
if (v___x_1002_ == 0)
{
lean_object* v_keyedConfig_1003_; uint8_t v_trackZetaDelta_1004_; lean_object* v_zetaDeltaSet_1005_; lean_object* v_lctx_1006_; lean_object* v_localInstances_1007_; lean_object* v_defEqCtx_x3f_1008_; lean_object* v_synthPendingDepth_1009_; lean_object* v_customCanUnfoldPredicate_x3f_1010_; uint8_t v_univApprox_1011_; uint8_t v_inTypeClassResolution_1012_; uint8_t v_cacheInferType_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; 
v_keyedConfig_1003_ = lean_ctor_get(v_a_984_, 0);
v_trackZetaDelta_1004_ = lean_ctor_get_uint8(v_a_984_, sizeof(void*)*7);
v_zetaDeltaSet_1005_ = lean_ctor_get(v_a_984_, 1);
v_lctx_1006_ = lean_ctor_get(v_a_984_, 2);
v_localInstances_1007_ = lean_ctor_get(v_a_984_, 3);
v_defEqCtx_x3f_1008_ = lean_ctor_get(v_a_984_, 4);
v_synthPendingDepth_1009_ = lean_ctor_get(v_a_984_, 5);
v_customCanUnfoldPredicate_x3f_1010_ = lean_ctor_get(v_a_984_, 6);
v_univApprox_1011_ = lean_ctor_get_uint8(v_a_984_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1012_ = lean_ctor_get_uint8(v_a_984_, sizeof(void*)*7 + 2);
v_cacheInferType_1013_ = lean_ctor_get_uint8(v_a_984_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1003_);
v___x_1014_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_a_982_, v_keyedConfig_1003_);
lean_inc(v_customCanUnfoldPredicate_x3f_1010_);
lean_inc(v_synthPendingDepth_1009_);
lean_inc(v_defEqCtx_x3f_1008_);
lean_inc_ref(v_localInstances_1007_);
lean_inc_ref(v_lctx_1006_);
lean_inc(v_zetaDeltaSet_1005_);
v___x_1015_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1015_, 0, v___x_1014_);
lean_ctor_set(v___x_1015_, 1, v_zetaDeltaSet_1005_);
lean_ctor_set(v___x_1015_, 2, v_lctx_1006_);
lean_ctor_set(v___x_1015_, 3, v_localInstances_1007_);
lean_ctor_set(v___x_1015_, 4, v_defEqCtx_x3f_1008_);
lean_ctor_set(v___x_1015_, 5, v_synthPendingDepth_1009_);
lean_ctor_set(v___x_1015_, 6, v_customCanUnfoldPredicate_x3f_1010_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*7, v_trackZetaDelta_1004_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*7 + 1, v_univApprox_1011_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1012_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*7 + 3, v_cacheInferType_1013_);
lean_inc_ref(v_e_981_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(v_e_981_, v_val_998_, v___x_1001_, v___x_1015_, v_a_985_, v_a_986_, v_a_987_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
lean_dec_ref_known(v___x_1015_, 7);
if (v___y_1017_ == 0)
{
lean_object* v_fst_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1041_; 
v_fst_1018_ = lean_ctor_get(v___y_1016_, 0);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___y_1016_);
if (v_isSharedCheck_1041_ == 0)
{
lean_object* v_unused_1042_; 
v_unused_1042_ = lean_ctor_get(v___y_1016_, 1);
lean_dec(v_unused_1042_);
v___x_1020_ = v___y_1016_;
v_isShared_1021_ = v_isSharedCheck_1041_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_fst_1018_);
lean_dec(v___y_1016_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1041_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
if (!lean_is_scalar(v_fst_1018_))
{
lean_object* v_val_1039_; uint8_t v_tag_1040_; 
lean_del_object(v___x_1020_);
lean_dec(v_val_998_);
lean_dec(v___y_989_);
lean_dec_ref(v_e_981_);
v_val_1039_ = lean_ctor_get(v_fst_1018_, 0);
lean_inc(v_val_1039_);
lean_dec_ref_known(v_fst_1018_, 1);
v_tag_1040_ = 0;
struct lean_results_1 _res = {v_val_1039_, v_tag_1040_};
return _res;
}
else
{
lean_object* v___x_1022_; lean_object* v_cache_1023_; lean_object* v_keyToExprs_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1038_; 
v___x_1022_ = lean_st_ref_take(v_a_983_);
v_cache_1023_ = lean_ctor_get(v___x_1022_, 0);
v_keyToExprs_1024_ = lean_ctor_get(v___x_1022_, 1);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1026_ = v___x_1022_;
v_isShared_1027_ = v_isSharedCheck_1038_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_keyToExprs_1024_);
lean_inc(v_cache_1023_);
lean_dec(v___x_1022_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1038_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v___x_1029_; 
lean_inc_ref(v_e_981_);
if (v_isShared_1021_ == 0)
{
lean_ctor_set_tag(v___x_1020_, 1);
lean_ctor_set(v___x_1020_, 1, v_val_998_);
lean_ctor_set(v___x_1020_, 0, v_e_981_);
v___x_1029_ = v___x_1020_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_e_981_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_val_998_);
v___x_1029_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
uint64_t v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1033_; 
v___x_1030_ = lean_unbox_uint64(v___y_989_);
lean_dec(v___y_989_);
v___x_1031_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(v_keyToExprs_1024_, v___x_1030_, v___x_1029_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 1, v___x_1031_);
v___x_1033_ = v___x_1026_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_cache_1023_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
v___x_1034_ = lean_st_ref_put(v_a_983_, v___x_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v_e_981_, v_tag_1035_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1043_; 
lean_dec(v_val_998_);
lean_dec(v___y_989_);
lean_dec_ref(v_e_981_);
v_tag_1043_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1043_};
return _res;
}
}
else
{
lean_object* v___y_1044_; uint8_t v___y_1045_; 
lean_inc_ref(v_e_981_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(v_e_981_, v_val_998_, v___x_1001_, v_a_984_, v_a_985_, v_a_986_, v_a_987_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
lean_object* v_fst_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1069_; 
v_fst_1046_ = lean_ctor_get(v___y_1044_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___y_1044_);
if (v_isSharedCheck_1069_ == 0)
{
lean_object* v_unused_1070_; 
v_unused_1070_ = lean_ctor_get(v___y_1044_, 1);
lean_dec(v_unused_1070_);
v___x_1048_ = v___y_1044_;
v_isShared_1049_ = v_isSharedCheck_1069_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_fst_1046_);
lean_dec(v___y_1044_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1069_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
if (!lean_is_scalar(v_fst_1046_))
{
lean_object* v_val_1067_; uint8_t v_tag_1068_; 
lean_del_object(v___x_1048_);
lean_dec(v_val_998_);
lean_dec(v___y_989_);
lean_dec_ref(v_e_981_);
v_val_1067_ = lean_ctor_get(v_fst_1046_, 0);
lean_inc(v_val_1067_);
lean_dec_ref_known(v_fst_1046_, 1);
v_tag_1068_ = 0;
struct lean_results_1 _res = {v_val_1067_, v_tag_1068_};
return _res;
}
else
{
lean_object* v___x_1050_; lean_object* v_cache_1051_; lean_object* v_keyToExprs_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1066_; 
v___x_1050_ = lean_st_ref_take(v_a_983_);
v_cache_1051_ = lean_ctor_get(v___x_1050_, 0);
v_keyToExprs_1052_ = lean_ctor_get(v___x_1050_, 1);
v_isSharedCheck_1066_ = !lean_is_exclusive(v___x_1050_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1054_ = v___x_1050_;
v_isShared_1055_ = v_isSharedCheck_1066_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_keyToExprs_1052_);
lean_inc(v_cache_1051_);
lean_dec(v___x_1050_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1066_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
lean_inc_ref(v_e_981_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set_tag(v___x_1048_, 1);
lean_ctor_set(v___x_1048_, 1, v_val_998_);
lean_ctor_set(v___x_1048_, 0, v_e_981_);
v___x_1057_ = v___x_1048_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_e_981_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_val_998_);
v___x_1057_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
uint64_t v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1058_ = lean_unbox_uint64(v___y_989_);
lean_dec(v___y_989_);
v___x_1059_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(v_keyToExprs_1052_, v___x_1058_, v___x_1057_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 1, v___x_1059_);
v___x_1061_ = v___x_1054_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_cache_1051_);
lean_ctor_set(v_reuseFailAlloc_1064_, 1, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1062_; uint8_t v_tag_1063_; 
v___x_1062_ = lean_st_ref_put(v_a_983_, v___x_1061_);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v_e_981_, v_tag_1063_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1071_; 
lean_dec(v_val_998_);
lean_dec(v___y_989_);
lean_dec_ref(v_e_981_);
v_tag_1071_ = 1;
struct lean_results_1 _res = {v___y_1044_, v_tag_1071_};
return _res;
}
}
}
else
{
lean_object* v___x_1072_; lean_object* v_cache_1073_; lean_object* v_keyToExprs_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1089_; 
lean_dec(v___x_997_);
v___x_1072_ = lean_st_ref_take(v_a_983_);
v_cache_1073_ = lean_ctor_get(v___x_1072_, 0);
v_keyToExprs_1074_ = lean_ctor_get(v___x_1072_, 1);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1076_ = v___x_1072_;
v_isShared_1077_ = v_isSharedCheck_1089_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_keyToExprs_1074_);
lean_inc(v_cache_1073_);
lean_dec(v___x_1072_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1089_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1080_; 
v___x_1078_ = lean_box(0);
lean_inc_ref(v_e_981_);
if (v_isShared_995_ == 0)
{
lean_ctor_set_tag(v___x_994_, 1);
lean_ctor_set(v___x_994_, 1, v___x_1078_);
lean_ctor_set(v___x_994_, 0, v_e_981_);
v___x_1080_ = v___x_994_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_e_981_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v___x_1078_);
v___x_1080_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
uint64_t v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1084_; 
v___x_1081_ = lean_unbox_uint64(v___y_989_);
lean_dec(v___y_989_);
v___x_1082_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(v_keyToExprs_1074_, v___x_1081_, v___x_1080_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 1, v___x_1082_);
v___x_1084_ = v___x_1076_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_cache_1073_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v___x_1082_);
v___x_1084_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
lean_object* v___x_1085_; uint8_t v_tag_1086_; 
v___x_1085_ = lean_st_ref_put(v_a_983_, v___x_1084_);
v_tag_1086_ = 0;
struct lean_results_1 _res = {v_e_981_, v_tag_1086_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1092_; 
lean_dec_ref(v_e_981_);
v_tag_1092_ = 1;
struct lean_results_1 _res = {v___y_989_, v_tag_1092_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Canonicalizer_canon___boxed(lean_object* v_e_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_){
_start:
{
uint8_t v_a_boxed_1101_; lean_object* v_res_1102_; 
v_a_boxed_1101_ = lean_unbox(v_a_1094_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_canon(v_e_1093_, v_a_boxed_1101_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
lean_dec(v_a_1095_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0(lean_object* v_00_u03b2_1103_, lean_object* v_m_1104_, uint64_t v_a_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___redArg(v_m_1104_, v_a_1105_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0___boxed(lean_object* v_00_u03b2_1107_, lean_object* v_m_1108_, lean_object* v_a_1109_){
_start:
{
uint64_t v_a_boxed_1110_; lean_object* v_res_1111_; 
v_a_boxed_1110_ = lean_unbox_uint64(v_a_1109_);
lean_dec_ref(v_a_1109_);
v_res_1111_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0(v_00_u03b2_1107_, v_m_1108_, v_a_boxed_1110_);
lean_dec_ref(v_m_1108_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1(lean_object* v_e_1112_, lean_object* v_as_1113_, lean_object* v_as_x27_1114_, lean_object* v_b_1115_, lean_object* v_a_1116_, uint8_t v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___redArg(v_e_1112_, v_as_x27_1114_, v_b_1115_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1___boxed(lean_object* v_e_1126_, lean_object* v_as_1127_, lean_object* v_as_x27_1128_, lean_object* v_b_1129_, lean_object* v_a_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
uint8_t v___y_9938__boxed_1138_; lean_object* v_res_1139_; 
v___y_9938__boxed_1138_ = lean_unbox(v___y_1131_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Canonicalizer_canon_spec__1(v_e_1126_, v_as_1127_, v_as_x27_1128_, v_b_1129_, v_a_1130_, v___y_9938__boxed_1138_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec(v_as_x27_1128_);
lean_dec(v_as_1127_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2(lean_object* v_00_u03b2_1140_, lean_object* v_m_1141_, uint64_t v_a_1142_, lean_object* v_b_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___redArg(v_m_1141_, v_a_1142_, v_b_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2___boxed(lean_object* v_00_u03b2_1145_, lean_object* v_m_1146_, lean_object* v_a_1147_, lean_object* v_b_1148_){
_start:
{
uint64_t v_a_boxed_1149_; lean_object* v_res_1150_; 
v_a_boxed_1149_ = lean_unbox_uint64(v_a_1147_);
lean_dec_ref(v_a_1147_);
v_res_1150_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2(v_00_u03b2_1145_, v_m_1146_, v_a_boxed_1149_, v_b_1148_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0(lean_object* v_00_u03b2_1151_, uint64_t v_a_1152_, lean_object* v_x_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___redArg(v_a_1152_, v_x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1155_, lean_object* v_a_1156_, lean_object* v_x_1157_){
_start:
{
uint64_t v_a_boxed_1158_; lean_object* v_res_1159_; 
v_a_boxed_1158_ = lean_unbox_uint64(v_a_1156_);
lean_dec_ref(v_a_1156_);
v_res_1159_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Canonicalizer_canon_spec__0_spec__0(v_00_u03b2_1155_, v_a_boxed_1158_, v_x_1157_);
lean_dec(v_x_1157_);
return v_res_1159_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3(lean_object* v_00_u03b2_1160_, uint64_t v_a_1161_, lean_object* v_x_1162_){
_start:
{
uint8_t v___x_1163_; 
v___x_1163_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___redArg(v_a_1161_, v_x_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1164_, lean_object* v_a_1165_, lean_object* v_x_1166_){
_start:
{
uint64_t v_a_boxed_1167_; uint8_t v_res_1168_; lean_object* v_r_1169_; 
v_a_boxed_1167_ = lean_unbox_uint64(v_a_1165_);
lean_dec_ref(v_a_1165_);
v_res_1168_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__3(v_00_u03b2_1164_, v_a_boxed_1167_, v_x_1166_);
lean_dec(v_x_1166_);
v_r_1169_ = lean_box(v_res_1168_);
return v_r_1169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4(lean_object* v_00_u03b2_1170_, lean_object* v_data_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4___redArg(v_data_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5(lean_object* v_00_u03b2_1173_, uint64_t v_a_1174_, lean_object* v_b_1175_, lean_object* v_x_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___redArg(v_a_1174_, v_b_1175_, v_x_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1178_, lean_object* v_a_1179_, lean_object* v_b_1180_, lean_object* v_x_1181_){
_start:
{
uint64_t v_a_boxed_1182_; lean_object* v_res_1183_; 
v_a_boxed_1182_ = lean_unbox_uint64(v_a_1179_);
lean_dec_ref(v_a_1179_);
v_res_1183_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__5(v_00_u03b2_1178_, v_a_boxed_1182_, v_b_1180_, v_x_1181_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1184_, lean_object* v_i_1185_, lean_object* v_source_1186_, lean_object* v_target_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5___redArg(v_i_1185_, v_source_1186_, v_target_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Canonicalizer_canon_spec__2_spec__4_spec__5_spec__6___redArg(v_x_1190_, v_x_1191_);
return v___x_1192_;
}
}
lean_object* runtime_initialize_Lean_Util_ShareCommon(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Raw(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Canonicalizer(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default = _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default();
lean_mark_persistent(l_Lean_Meta_Canonicalizer_instInhabitedExprVisited_default);
l_Lean_Meta_Canonicalizer_instInhabitedExprVisited = _init_l_Lean_Meta_Canonicalizer_instInhabitedExprVisited();
lean_mark_persistent(l_Lean_Meta_Canonicalizer_instInhabitedExprVisited);
l_Lean_Meta_Canonicalizer_instInhabitedState = _init_l_Lean_Meta_Canonicalizer_instInhabitedState();
lean_mark_persistent(l_Lean_Meta_Canonicalizer_instInhabitedState);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Canonicalizer(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_ShareCommon(uint8_t builtin);
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Raw(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Canonicalizer(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Canonicalizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Canonicalizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Canonicalizer(builtin);
}
#ifdef __cplusplus
}
#endif
