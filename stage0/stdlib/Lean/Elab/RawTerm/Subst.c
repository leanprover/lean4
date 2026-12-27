// Lean compiler output
// Module: Lean.Elab.RawTerm.Subst
// Imports: public import Lean.Expr import Init.While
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
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_instBEqLiftKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instBEqLiftKey_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_RawTerm_instBEqLiftKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_RawTerm_instBEqLiftKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_RawTerm_instBEqLiftKey___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_instBEqLiftKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_RawTerm_instBEqLiftKey = (const lean_object*)&l_Lean_Elab_RawTerm_instBEqLiftKey___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Elab_RawTerm_instHashableLiftKey_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instHashableLiftKey_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_RawTerm_instHashableLiftKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_RawTerm_instHashableLiftKey_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_RawTerm_instHashableLiftKey___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_instHashableLiftKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_RawTerm_instHashableLiftKey = (const lean_object*)&l_Lean_Elab_RawTerm_instHashableLiftKey___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_liftMemo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0;
static lean_once_cell_t l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_betaMemo(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_RawTerm_stripMData___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_stripMData___closed__0;
static lean_once_cell_t l_Lean_Elab_RawTerm_stripMData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_stripMData___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_stripMData(lean_object*);
LEAN_EXPORT size_t l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(lean_object* v_e_1_){
_start:
{
size_t v___x_2_; 
v___x_2_ = lean_ptr_addr(v_e_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl___boxed(lean_object* v_e_3_){
_start:
{
size_t v_res_4_; lean_object* v_r_5_; 
v_res_4_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(v_e_3_);
lean_dec_ref(v_e_3_);
v_r_5_ = lean_box_usize(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_instBEqLiftKey_beq(lean_object* v_x_6_, lean_object* v_x_7_){
_start:
{
size_t v_ptr_8_; lean_object* v_cutoff_9_; lean_object* v_amount_10_; size_t v_ptr_11_; lean_object* v_cutoff_12_; lean_object* v_amount_13_; uint8_t v___x_14_; 
v_ptr_8_ = lean_ctor_get_usize(v_x_6_, 2);
v_cutoff_9_ = lean_ctor_get(v_x_6_, 0);
v_amount_10_ = lean_ctor_get(v_x_6_, 1);
v_ptr_11_ = lean_ctor_get_usize(v_x_7_, 2);
v_cutoff_12_ = lean_ctor_get(v_x_7_, 0);
v_amount_13_ = lean_ctor_get(v_x_7_, 1);
v___x_14_ = lean_usize_dec_eq(v_ptr_8_, v_ptr_11_);
if (v___x_14_ == 0)
{
return v___x_14_;
}
else
{
uint8_t v___x_15_; 
v___x_15_ = lean_nat_dec_eq(v_cutoff_9_, v_cutoff_12_);
if (v___x_15_ == 0)
{
return v___x_15_;
}
else
{
uint8_t v___x_16_; 
v___x_16_ = lean_nat_dec_eq(v_amount_10_, v_amount_13_);
return v___x_16_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instBEqLiftKey_beq___boxed(lean_object* v_x_17_, lean_object* v_x_18_){
_start:
{
uint8_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = l_Lean_Elab_RawTerm_instBEqLiftKey_beq(v_x_17_, v_x_18_);
lean_dec_ref(v_x_18_);
lean_dec_ref(v_x_17_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
LEAN_EXPORT uint64_t l_Lean_Elab_RawTerm_instHashableLiftKey_hash(lean_object* v_t_23_){
_start:
{
size_t v_ptr_24_; lean_object* v_cutoff_25_; lean_object* v_amount_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; uint64_t v___x_30_; uint64_t v___x_31_; 
v_ptr_24_ = lean_ctor_get_usize(v_t_23_, 2);
v_cutoff_25_ = lean_ctor_get(v_t_23_, 0);
v_amount_26_ = lean_ctor_get(v_t_23_, 1);
v___x_27_ = lean_usize_to_uint64(v_ptr_24_);
v___x_28_ = lean_uint64_of_nat(v_cutoff_25_);
v___x_29_ = lean_uint64_mix_hash(v___x_27_, v___x_28_);
v___x_30_ = lean_uint64_of_nat(v_amount_26_);
v___x_31_ = lean_uint64_mix_hash(v___x_29_, v___x_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instHashableLiftKey_hash___boxed(lean_object* v_t_32_){
_start:
{
uint64_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_Lean_Elab_RawTerm_instHashableLiftKey_hash(v_t_32_);
lean_dec_ref(v_t_32_);
v_r_34_ = lean_box_uint64(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(lean_object* v_a_37_, lean_object* v_x_38_){
_start:
{
if (!lean_is_scalar(v_x_38_))
{
lean_object* v_key_40_; lean_object* v_value_41_; lean_object* v_tail_42_; uint8_t v___x_43_; 
v_key_40_ = lean_ctor_get(v_x_38_, 0);
v_value_41_ = lean_ctor_get(v_x_38_, 1);
v_tail_42_ = lean_ctor_get(v_x_38_, 2);
v___x_43_ = l_Lean_Elab_RawTerm_instBEqLiftKey_beq(v_key_40_, v_a_37_);
if (v___x_43_ == 0)
{
v_x_38_ = v_tail_42_;
goto _start;
}
else
{
lean_object* v___x_45_; 
lean_inc(v_value_41_);
v___x_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_45_, 0, v_value_41_);
return v___x_45_;
}
}
else
{
lean_object* v___x_39_; 
v___x_39_ = lean_box(0);
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg___boxed(lean_object* v_a_46_, lean_object* v_x_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(v_a_46_, v_x_47_);
lean_dec(v_x_47_);
lean_dec_ref(v_a_46_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(lean_object* v_m_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_buckets_51_; lean_object* v___x_52_; uint64_t v___x_53_; uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v_fold_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; size_t v___x_60_; size_t v___x_61_; size_t v___x_62_; size_t v___x_63_; size_t v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v_buckets_51_ = lean_ctor_get(v_m_49_, 1);
v___x_52_ = lean_array_get_size(v_buckets_51_);
v___x_53_ = l_Lean_Elab_RawTerm_instHashableLiftKey_hash(v_a_50_);
v___x_54_ = 32ULL;
v___x_55_ = lean_uint64_shift_right(v___x_53_, v___x_54_);
v_fold_56_ = lean_uint64_xor(v___x_53_, v___x_55_);
v___x_57_ = 16ULL;
v___x_58_ = lean_uint64_shift_right(v_fold_56_, v___x_57_);
v___x_59_ = lean_uint64_xor(v_fold_56_, v___x_58_);
v___x_60_ = lean_uint64_to_usize(v___x_59_);
v___x_61_ = lean_usize_of_nat(v___x_52_);
v___x_62_ = ((size_t)1ULL);
v___x_63_ = lean_usize_sub(v___x_61_, v___x_62_);
v___x_64_ = lean_usize_land(v___x_60_, v___x_63_);
v___x_65_ = lean_array_uget_borrowed(v_buckets_51_, v___x_64_);
v___x_66_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(v_a_50_, v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg___boxed(lean_object* v_m_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(v_m_67_, v_a_68_);
lean_dec_ref(v_a_68_);
lean_dec_ref(v_m_67_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(lean_object* v_a_70_, lean_object* v_b_71_, lean_object* v_x_72_){
_start:
{
if (!lean_is_scalar(v_x_72_))
{
lean_object* v_key_73_; lean_object* v_value_74_; lean_object* v_tail_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_87_; 
v_key_73_ = lean_ctor_get(v_x_72_, 0);
v_value_74_ = lean_ctor_get(v_x_72_, 1);
v_tail_75_ = lean_ctor_get(v_x_72_, 2);
v_isSharedCheck_87_ = !lean_is_exclusive(v_x_72_);
if (v_isSharedCheck_87_ == 0)
{
v___x_77_ = v_x_72_;
v_isShared_78_ = v_isSharedCheck_87_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_tail_75_);
lean_inc(v_value_74_);
lean_inc(v_key_73_);
lean_dec(v_x_72_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_87_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; 
v___x_79_ = l_Lean_Elab_RawTerm_instBEqLiftKey_beq(v_key_73_, v_a_70_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_80_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(v_a_70_, v_b_71_, v_tail_75_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 2, v___x_80_);
v___x_82_ = v___x_77_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_key_73_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_value_74_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v___x_80_);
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
lean_object* v___x_85_; 
lean_dec(v_value_74_);
lean_dec(v_key_73_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 1, v_b_71_);
lean_ctor_set(v___x_77_, 0, v_a_70_);
v___x_85_ = v___x_77_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_a_70_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_b_71_);
lean_ctor_set(v_reuseFailAlloc_86_, 2, v_tail_75_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
return v___x_85_;
}
}
}
}
else
{
lean_dec(v_b_71_);
lean_dec_ref(v_a_70_);
return v_x_72_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(lean_object* v_a_88_, lean_object* v_x_89_){
_start:
{
if (!lean_is_scalar(v_x_89_))
{
lean_object* v_key_91_; lean_object* v_tail_92_; uint8_t v___x_93_; 
v_key_91_ = lean_ctor_get(v_x_89_, 0);
v_tail_92_ = lean_ctor_get(v_x_89_, 2);
v___x_93_ = l_Lean_Elab_RawTerm_instBEqLiftKey_beq(v_key_91_, v_a_88_);
if (v___x_93_ == 0)
{
v_x_89_ = v_tail_92_;
goto _start;
}
else
{
return v___x_93_;
}
}
else
{
uint8_t v___x_90_; 
v___x_90_ = 0;
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_95_, lean_object* v_x_96_){
_start:
{
uint8_t v_res_97_; lean_object* v_r_98_; 
v_res_97_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(v_a_95_, v_x_96_);
lean_dec(v_x_96_);
lean_dec_ref(v_a_95_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_99_, lean_object* v_x_100_){
_start:
{
if (!lean_is_scalar(v_x_100_))
{
lean_object* v_key_101_; lean_object* v_value_102_; lean_object* v_tail_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_126_; 
v_key_101_ = lean_ctor_get(v_x_100_, 0);
v_value_102_ = lean_ctor_get(v_x_100_, 1);
v_tail_103_ = lean_ctor_get(v_x_100_, 2);
v_isSharedCheck_126_ = !lean_is_exclusive(v_x_100_);
if (v_isSharedCheck_126_ == 0)
{
v___x_105_ = v_x_100_;
v_isShared_106_ = v_isSharedCheck_126_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_tail_103_);
lean_inc(v_value_102_);
lean_inc(v_key_101_);
lean_dec(v_x_100_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_126_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_107_; uint64_t v___x_108_; uint64_t v___x_109_; uint64_t v___x_110_; uint64_t v_fold_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; size_t v___x_119_; lean_object* v___x_120_; lean_object* v___x_122_; 
v___x_107_ = lean_array_get_size(v_x_99_);
v___x_108_ = l_Lean_Elab_RawTerm_instHashableLiftKey_hash(v_key_101_);
v___x_109_ = 32ULL;
v___x_110_ = lean_uint64_shift_right(v___x_108_, v___x_109_);
v_fold_111_ = lean_uint64_xor(v___x_108_, v___x_110_);
v___x_112_ = 16ULL;
v___x_113_ = lean_uint64_shift_right(v_fold_111_, v___x_112_);
v___x_114_ = lean_uint64_xor(v_fold_111_, v___x_113_);
v___x_115_ = lean_uint64_to_usize(v___x_114_);
v___x_116_ = lean_usize_of_nat(v___x_107_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_sub(v___x_116_, v___x_117_);
v___x_119_ = lean_usize_land(v___x_115_, v___x_118_);
v___x_120_ = lean_array_uget_borrowed(v_x_99_, v___x_119_);
lean_inc(v___x_120_);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 2, v___x_120_);
v___x_122_ = v___x_105_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_key_101_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_value_102_);
lean_ctor_set(v_reuseFailAlloc_125_, 2, v___x_120_);
v___x_122_ = v_reuseFailAlloc_125_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
lean_object* v___x_123_; 
v___x_123_ = lean_array_uset(v_x_99_, v___x_119_, v___x_122_);
v_x_99_ = v___x_123_;
v_x_100_ = v_tail_103_;
goto _start;
}
}
}
else
{
return v_x_99_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(lean_object* v_i_127_, lean_object* v_source_128_, lean_object* v_target_129_){
_start:
{
lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_130_ = lean_array_get_size(v_source_128_);
v___x_131_ = lean_nat_dec_lt(v_i_127_, v___x_130_);
if (v___x_131_ == 0)
{
lean_dec_ref(v_source_128_);
lean_dec(v_i_127_);
return v_target_129_;
}
else
{
lean_object* v_xs_132_; lean_object* v_es_133_; lean_object* v___x_134_; lean_object* v_source_135_; lean_object* v_target_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v_xs_132_ = lean_ensure_exclusive_array(v_source_128_);
v_es_133_ = lean_array_fget_borrowed(v_xs_132_, v_i_127_);
v___x_134_ = lean_box(0);
v_source_135_ = lean_array_fset_exclusive_no_dec(v_xs_132_, v_i_127_, v___x_134_);
v_target_136_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_129_, v_es_133_);
v___x_137_ = lean_unsigned_to_nat(1u);
v___x_138_ = lean_nat_add(v_i_127_, v___x_137_);
lean_dec(v_i_127_);
v_i_127_ = v___x_138_;
v_source_128_ = v_source_135_;
v_target_129_ = v_target_136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(lean_object* v_data_140_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v_nbuckets_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_141_ = lean_array_get_size(v_data_140_);
v___x_142_ = lean_unsigned_to_nat(2u);
v_nbuckets_143_ = lean_nat_mul(v___x_141_, v___x_142_);
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = lean_box(0);
v___x_146_ = lean_mk_array(v_nbuckets_143_, v___x_145_);
v___x_147_ = lean_array_propagate_mark(v_data_140_, v___x_146_);
v___x_148_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(v___x_144_, v_data_140_, v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(lean_object* v_m_149_, lean_object* v_a_150_, lean_object* v_b_151_){
_start:
{
lean_object* v_size_152_; lean_object* v_buckets_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_196_; 
v_size_152_ = lean_ctor_get(v_m_149_, 0);
v_buckets_153_ = lean_ctor_get(v_m_149_, 1);
v_isSharedCheck_196_ = !lean_is_exclusive(v_m_149_);
if (v_isSharedCheck_196_ == 0)
{
v___x_155_ = v_m_149_;
v_isShared_156_ = v_isSharedCheck_196_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_buckets_153_);
lean_inc(v_size_152_);
lean_dec(v_m_149_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_196_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; uint64_t v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; uint64_t v_fold_161_; uint64_t v___x_162_; uint64_t v___x_163_; uint64_t v___x_164_; size_t v___x_165_; size_t v___x_166_; size_t v___x_167_; size_t v___x_168_; size_t v___x_169_; lean_object* v_bkt_170_; uint8_t v___x_171_; 
v___x_157_ = lean_array_get_size(v_buckets_153_);
v___x_158_ = l_Lean_Elab_RawTerm_instHashableLiftKey_hash(v_a_150_);
v___x_159_ = 32ULL;
v___x_160_ = lean_uint64_shift_right(v___x_158_, v___x_159_);
v_fold_161_ = lean_uint64_xor(v___x_158_, v___x_160_);
v___x_162_ = 16ULL;
v___x_163_ = lean_uint64_shift_right(v_fold_161_, v___x_162_);
v___x_164_ = lean_uint64_xor(v_fold_161_, v___x_163_);
v___x_165_ = lean_uint64_to_usize(v___x_164_);
v___x_166_ = lean_usize_of_nat(v___x_157_);
v___x_167_ = ((size_t)1ULL);
v___x_168_ = lean_usize_sub(v___x_166_, v___x_167_);
v___x_169_ = lean_usize_land(v___x_165_, v___x_168_);
v_bkt_170_ = lean_array_uget_borrowed(v_buckets_153_, v___x_169_);
v___x_171_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(v_a_150_, v_bkt_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v_size_x27_173_; lean_object* v___x_174_; lean_object* v_buckets_x27_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v_size_x27_173_ = lean_nat_add(v_size_152_, v___x_172_);
lean_dec(v_size_152_);
lean_inc(v_bkt_170_);
v___x_174_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_174_, 0, v_a_150_);
lean_ctor_set(v___x_174_, 1, v_b_151_);
lean_ctor_set(v___x_174_, 2, v_bkt_170_);
v_buckets_x27_175_ = lean_array_uset(v_buckets_153_, v___x_169_, v___x_174_);
v___x_176_ = lean_unsigned_to_nat(4u);
v___x_177_ = lean_nat_mul(v_size_x27_173_, v___x_176_);
v___x_178_ = lean_unsigned_to_nat(3u);
v___x_179_ = lean_nat_div(v___x_177_, v___x_178_);
lean_dec(v___x_177_);
v___x_180_ = lean_array_get_size(v_buckets_x27_175_);
v___x_181_ = lean_nat_dec_le(v___x_179_, v___x_180_);
lean_dec(v___x_179_);
if (v___x_181_ == 0)
{
lean_object* v_val_182_; lean_object* v___x_184_; 
v_val_182_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(v_buckets_x27_175_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v_val_182_);
lean_ctor_set(v___x_155_, 0, v_size_x27_173_);
v___x_184_ = v___x_155_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_size_x27_173_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_val_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
else
{
lean_object* v___x_187_; 
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v_buckets_x27_175_);
lean_ctor_set(v___x_155_, 0, v_size_x27_173_);
v___x_187_ = v___x_155_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_size_x27_173_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_buckets_x27_175_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
else
{
lean_object* v___x_189_; lean_object* v_buckets_x27_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_194_; 
lean_inc(v_bkt_170_);
v___x_189_ = lean_box(0);
v_buckets_x27_190_ = lean_array_uset(v_buckets_153_, v___x_169_, v___x_189_);
v___x_191_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(v_a_150_, v_b_151_, v_bkt_170_);
v___x_192_ = lean_array_uset(v_buckets_x27_190_, v___x_169_, v___x_191_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___x_192_);
v___x_194_ = v___x_155_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_size_152_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v___x_192_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
return v___x_194_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(lean_object* v_d_197_, lean_object* v_e_198_, lean_object* v_s_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = l_Lean_Expr_looseBVarRange(v_e_198_);
v___x_202_ = lean_nat_dec_le(v___x_201_, v_s_199_);
lean_dec(v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v_map_203_; lean_object* v_keep_204_; size_t v___x_205_; lean_object* v_key_206_; lean_object* v_r_208_; lean_object* v_map_209_; lean_object* v_keep_210_; lean_object* v_r_216_; lean_object* v___y_217_; lean_object* v___x_220_; 
v_map_203_ = lean_ctor_get(v_a_200_, 0);
v_keep_204_ = lean_ctor_get(v_a_200_, 1);
v___x_205_ = lean_ptr_addr(v_e_198_);
lean_inc(v_d_197_);
lean_inc(v_s_199_);
v_key_206_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1);
lean_ctor_set(v_key_206_, 0, v_s_199_);
lean_ctor_set(v_key_206_, 1, v_d_197_);
lean_ctor_set_usize(v_key_206_, 2, v___x_205_);
v___x_220_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(v_map_203_, v_key_206_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_222_; 
lean_dec_ref_known(v_key_206_, 2);
lean_dec(v_s_199_);
lean_dec_ref(v_e_198_);
lean_dec(v_d_197_);
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v_val_221_);
lean_ctor_set(v___x_222_, 1, v_a_200_);
return v___x_222_;
}
else
{
lean_dec(v___x_220_);
switch(lean_ptr_tag(v_e_198_))
{
case 0:
{
lean_object* v_deBruijnIndex_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
lean_inc_ref(v_keep_204_);
lean_inc_ref(v_map_203_);
lean_dec_ref(v_a_200_);
lean_dec(v_s_199_);
v_deBruijnIndex_223_ = lean_ctor_get(v_e_198_, 0);
v___x_224_ = lean_nat_add(v_deBruijnIndex_223_, v_d_197_);
lean_dec(v_d_197_);
v___x_225_ = l_Lean_mkBVar(v___x_224_);
v_r_208_ = v___x_225_;
v_map_209_ = v_map_203_;
v_keep_210_ = v_keep_204_;
goto v___jp_207_;
}
case 5:
{
lean_object* v_fn_226_; lean_object* v_arg_227_; lean_object* v___x_228_; lean_object* v_fst_229_; lean_object* v_snd_230_; lean_object* v___x_231_; lean_object* v_fst_232_; lean_object* v_snd_233_; size_t v___x_234_; size_t v___x_235_; uint8_t v___x_236_; 
v_fn_226_ = lean_ctor_get(v_e_198_, 0);
v_arg_227_ = lean_ctor_get(v_e_198_, 1);
lean_inc(v_s_199_);
lean_inc_ref(v_fn_226_);
lean_inc(v_d_197_);
v___x_228_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_fn_226_, v_s_199_, v_a_200_);
v_fst_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_fst_229_);
v_snd_230_ = lean_ctor_get(v___x_228_, 1);
lean_inc(v_snd_230_);
lean_dec_ref(v___x_228_);
lean_inc_ref(v_arg_227_);
v___x_231_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_arg_227_, v_s_199_, v_snd_230_);
v_fst_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_fst_232_);
v_snd_233_ = lean_ctor_get(v___x_231_, 1);
lean_inc(v_snd_233_);
lean_dec_ref(v___x_231_);
v___x_234_ = lean_ptr_addr(v_fn_226_);
v___x_235_ = lean_ptr_addr(v_fst_229_);
v___x_236_ = lean_usize_dec_eq(v___x_234_, v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; 
v___x_237_ = l_Lean_Expr_app___override(v_fst_229_, v_fst_232_);
v_r_216_ = v___x_237_;
v___y_217_ = v_snd_233_;
goto v___jp_215_;
}
else
{
size_t v___x_238_; size_t v___x_239_; uint8_t v___x_240_; 
v___x_238_ = lean_ptr_addr(v_arg_227_);
v___x_239_ = lean_ptr_addr(v_fst_232_);
v___x_240_ = lean_usize_dec_eq(v___x_238_, v___x_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; 
v___x_241_ = l_Lean_Expr_app___override(v_fst_229_, v_fst_232_);
v_r_216_ = v___x_241_;
v___y_217_ = v_snd_233_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_232_);
lean_dec(v_fst_229_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_233_;
goto v___jp_215_;
}
}
}
case 6:
{
lean_object* v_binderName_242_; lean_object* v_binderType_243_; lean_object* v_body_244_; uint8_t v_binderInfo_245_; lean_object* v___x_246_; lean_object* v_fst_247_; lean_object* v_snd_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v_fst_252_; lean_object* v_snd_253_; size_t v___x_254_; size_t v___x_255_; uint8_t v___x_256_; 
v_binderName_242_ = lean_ctor_get(v_e_198_, 0);
v_binderType_243_ = lean_ctor_get(v_e_198_, 1);
v_body_244_ = lean_ctor_get(v_e_198_, 2);
v_binderInfo_245_ = lean_ctor_get_uint8(v_e_198_, sizeof(void*)*3 + 8);
lean_inc(v_s_199_);
lean_inc_ref(v_binderType_243_);
lean_inc(v_d_197_);
v___x_246_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_binderType_243_, v_s_199_, v_a_200_);
v_fst_247_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_fst_247_);
v_snd_248_ = lean_ctor_get(v___x_246_, 1);
lean_inc(v_snd_248_);
lean_dec_ref(v___x_246_);
v___x_249_ = lean_unsigned_to_nat(1u);
v___x_250_ = lean_nat_add(v_s_199_, v___x_249_);
lean_dec(v_s_199_);
lean_inc_ref(v_body_244_);
v___x_251_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_body_244_, v___x_250_, v_snd_248_);
v_fst_252_ = lean_ctor_get(v___x_251_, 0);
lean_inc(v_fst_252_);
v_snd_253_ = lean_ctor_get(v___x_251_, 1);
lean_inc(v_snd_253_);
lean_dec_ref(v___x_251_);
v___x_254_ = lean_ptr_addr(v_binderType_243_);
v___x_255_ = lean_ptr_addr(v_fst_247_);
v___x_256_ = lean_usize_dec_eq(v___x_254_, v___x_255_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; 
lean_inc(v_binderName_242_);
v___x_257_ = l_Lean_Expr_lam___override(v_binderName_242_, v_fst_247_, v_fst_252_, v_binderInfo_245_);
v_r_216_ = v___x_257_;
v___y_217_ = v_snd_253_;
goto v___jp_215_;
}
else
{
size_t v___x_258_; size_t v___x_259_; uint8_t v___x_260_; 
v___x_258_ = lean_ptr_addr(v_body_244_);
v___x_259_ = lean_ptr_addr(v_fst_252_);
v___x_260_ = lean_usize_dec_eq(v___x_258_, v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
lean_inc(v_binderName_242_);
v___x_261_ = l_Lean_Expr_lam___override(v_binderName_242_, v_fst_247_, v_fst_252_, v_binderInfo_245_);
v_r_216_ = v___x_261_;
v___y_217_ = v_snd_253_;
goto v___jp_215_;
}
else
{
uint8_t v___x_262_; 
v___x_262_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_245_, v_binderInfo_245_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; 
lean_inc(v_binderName_242_);
v___x_263_ = l_Lean_Expr_lam___override(v_binderName_242_, v_fst_247_, v_fst_252_, v_binderInfo_245_);
v_r_216_ = v___x_263_;
v___y_217_ = v_snd_253_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_252_);
lean_dec(v_fst_247_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_253_;
goto v___jp_215_;
}
}
}
}
case 7:
{
lean_object* v_binderName_264_; lean_object* v_binderType_265_; lean_object* v_body_266_; uint8_t v_binderInfo_267_; lean_object* v___x_268_; lean_object* v_fst_269_; lean_object* v_snd_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v_fst_274_; lean_object* v_snd_275_; size_t v___x_276_; size_t v___x_277_; uint8_t v___x_278_; 
v_binderName_264_ = lean_ctor_get(v_e_198_, 0);
v_binderType_265_ = lean_ctor_get(v_e_198_, 1);
v_body_266_ = lean_ctor_get(v_e_198_, 2);
v_binderInfo_267_ = lean_ctor_get_uint8(v_e_198_, sizeof(void*)*3 + 8);
lean_inc(v_s_199_);
lean_inc_ref(v_binderType_265_);
lean_inc(v_d_197_);
v___x_268_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_binderType_265_, v_s_199_, v_a_200_);
v_fst_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_fst_269_);
v_snd_270_ = lean_ctor_get(v___x_268_, 1);
lean_inc(v_snd_270_);
lean_dec_ref(v___x_268_);
v___x_271_ = lean_unsigned_to_nat(1u);
v___x_272_ = lean_nat_add(v_s_199_, v___x_271_);
lean_dec(v_s_199_);
lean_inc_ref(v_body_266_);
v___x_273_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_body_266_, v___x_272_, v_snd_270_);
v_fst_274_ = lean_ctor_get(v___x_273_, 0);
lean_inc(v_fst_274_);
v_snd_275_ = lean_ctor_get(v___x_273_, 1);
lean_inc(v_snd_275_);
lean_dec_ref(v___x_273_);
v___x_276_ = lean_ptr_addr(v_binderType_265_);
v___x_277_ = lean_ptr_addr(v_fst_269_);
v___x_278_ = lean_usize_dec_eq(v___x_276_, v___x_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; 
lean_inc(v_binderName_264_);
v___x_279_ = l_Lean_Expr_forallE___override(v_binderName_264_, v_fst_269_, v_fst_274_, v_binderInfo_267_);
v_r_216_ = v___x_279_;
v___y_217_ = v_snd_275_;
goto v___jp_215_;
}
else
{
size_t v___x_280_; size_t v___x_281_; uint8_t v___x_282_; 
v___x_280_ = lean_ptr_addr(v_body_266_);
v___x_281_ = lean_ptr_addr(v_fst_274_);
v___x_282_ = lean_usize_dec_eq(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
lean_inc(v_binderName_264_);
v___x_283_ = l_Lean_Expr_forallE___override(v_binderName_264_, v_fst_269_, v_fst_274_, v_binderInfo_267_);
v_r_216_ = v___x_283_;
v___y_217_ = v_snd_275_;
goto v___jp_215_;
}
else
{
uint8_t v___x_284_; 
v___x_284_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_267_, v_binderInfo_267_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; 
lean_inc(v_binderName_264_);
v___x_285_ = l_Lean_Expr_forallE___override(v_binderName_264_, v_fst_269_, v_fst_274_, v_binderInfo_267_);
v_r_216_ = v___x_285_;
v___y_217_ = v_snd_275_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_274_);
lean_dec(v_fst_269_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_275_;
goto v___jp_215_;
}
}
}
}
case 8:
{
lean_object* v_declName_286_; lean_object* v_type_287_; lean_object* v_value_288_; lean_object* v_body_289_; uint8_t v_nondep_290_; lean_object* v___x_291_; lean_object* v_fst_292_; lean_object* v_snd_293_; lean_object* v___x_294_; lean_object* v_fst_295_; lean_object* v_snd_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v_fst_300_; lean_object* v_snd_301_; size_t v___x_302_; size_t v___x_303_; uint8_t v___x_304_; 
v_declName_286_ = lean_ctor_get(v_e_198_, 0);
v_type_287_ = lean_ctor_get(v_e_198_, 1);
v_value_288_ = lean_ctor_get(v_e_198_, 2);
v_body_289_ = lean_ctor_get(v_e_198_, 3);
v_nondep_290_ = lean_ctor_get_uint8(v_e_198_, sizeof(void*)*4 + 8);
lean_inc_n(v_s_199_, 2);
lean_inc_ref(v_type_287_);
lean_inc_n(v_d_197_, 2);
v___x_291_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_type_287_, v_s_199_, v_a_200_);
v_fst_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_fst_292_);
v_snd_293_ = lean_ctor_get(v___x_291_, 1);
lean_inc(v_snd_293_);
lean_dec_ref(v___x_291_);
lean_inc_ref(v_value_288_);
v___x_294_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_value_288_, v_s_199_, v_snd_293_);
v_fst_295_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_fst_295_);
v_snd_296_ = lean_ctor_get(v___x_294_, 1);
lean_inc(v_snd_296_);
lean_dec_ref(v___x_294_);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_s_199_, v___x_297_);
lean_dec(v_s_199_);
lean_inc_ref(v_body_289_);
v___x_299_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_body_289_, v___x_298_, v_snd_296_);
v_fst_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_fst_300_);
v_snd_301_ = lean_ctor_get(v___x_299_, 1);
lean_inc(v_snd_301_);
lean_dec_ref(v___x_299_);
v___x_302_ = lean_ptr_addr(v_type_287_);
v___x_303_ = lean_ptr_addr(v_fst_292_);
v___x_304_ = lean_usize_dec_eq(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
lean_inc(v_declName_286_);
v___x_305_ = l_Lean_Expr_letE___override(v_declName_286_, v_fst_292_, v_fst_295_, v_fst_300_, v_nondep_290_);
v_r_216_ = v___x_305_;
v___y_217_ = v_snd_301_;
goto v___jp_215_;
}
else
{
size_t v___x_306_; size_t v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_ptr_addr(v_value_288_);
v___x_307_ = lean_ptr_addr(v_fst_295_);
v___x_308_ = lean_usize_dec_eq(v___x_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
lean_inc(v_declName_286_);
v___x_309_ = l_Lean_Expr_letE___override(v_declName_286_, v_fst_292_, v_fst_295_, v_fst_300_, v_nondep_290_);
v_r_216_ = v___x_309_;
v___y_217_ = v_snd_301_;
goto v___jp_215_;
}
else
{
size_t v___x_310_; size_t v___x_311_; uint8_t v___x_312_; 
v___x_310_ = lean_ptr_addr(v_body_289_);
v___x_311_ = lean_ptr_addr(v_fst_300_);
v___x_312_ = lean_usize_dec_eq(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; 
lean_inc(v_declName_286_);
v___x_313_ = l_Lean_Expr_letE___override(v_declName_286_, v_fst_292_, v_fst_295_, v_fst_300_, v_nondep_290_);
v_r_216_ = v___x_313_;
v___y_217_ = v_snd_301_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_300_);
lean_dec(v_fst_295_);
lean_dec(v_fst_292_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_301_;
goto v___jp_215_;
}
}
}
}
case 10:
{
lean_object* v_data_314_; lean_object* v_expr_315_; lean_object* v___x_316_; lean_object* v_fst_317_; lean_object* v_snd_318_; size_t v___x_319_; size_t v___x_320_; uint8_t v___x_321_; 
v_data_314_ = lean_ctor_get(v_e_198_, 0);
v_expr_315_ = lean_ctor_get(v_e_198_, 1);
lean_inc_ref(v_expr_315_);
v___x_316_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_expr_315_, v_s_199_, v_a_200_);
v_fst_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_fst_317_);
v_snd_318_ = lean_ctor_get(v___x_316_, 1);
lean_inc(v_snd_318_);
lean_dec_ref(v___x_316_);
v___x_319_ = lean_ptr_addr(v_expr_315_);
v___x_320_ = lean_ptr_addr(v_fst_317_);
v___x_321_ = lean_usize_dec_eq(v___x_319_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; 
lean_inc(v_data_314_);
v___x_322_ = l_Lean_Expr_mdata___override(v_data_314_, v_fst_317_);
v_r_216_ = v___x_322_;
v___y_217_ = v_snd_318_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_317_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_318_;
goto v___jp_215_;
}
}
case 11:
{
lean_object* v_typeName_323_; lean_object* v_idx_324_; lean_object* v_struct_325_; lean_object* v___x_326_; lean_object* v_fst_327_; lean_object* v_snd_328_; size_t v___x_329_; size_t v___x_330_; uint8_t v___x_331_; 
v_typeName_323_ = lean_ctor_get(v_e_198_, 0);
v_idx_324_ = lean_ctor_get(v_e_198_, 1);
v_struct_325_ = lean_ctor_get(v_e_198_, 2);
lean_inc_ref(v_struct_325_);
v___x_326_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_197_, v_struct_325_, v_s_199_, v_a_200_);
v_fst_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc(v_fst_327_);
v_snd_328_ = lean_ctor_get(v___x_326_, 1);
lean_inc(v_snd_328_);
lean_dec_ref(v___x_326_);
v___x_329_ = lean_ptr_addr(v_struct_325_);
v___x_330_ = lean_ptr_addr(v_fst_327_);
v___x_331_ = lean_usize_dec_eq(v___x_329_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
lean_inc(v_idx_324_);
lean_inc(v_typeName_323_);
v___x_332_ = l_Lean_Expr_proj___override(v_typeName_323_, v_idx_324_, v_fst_327_);
v_r_216_ = v___x_332_;
v___y_217_ = v_snd_328_;
goto v___jp_215_;
}
else
{
lean_dec(v_fst_327_);
lean_inc_ref(v_e_198_);
v_r_216_ = v_e_198_;
v___y_217_ = v_snd_328_;
goto v___jp_215_;
}
}
default: 
{
lean_inc_ref(v_keep_204_);
lean_inc_ref(v_map_203_);
lean_dec_ref(v_a_200_);
lean_dec(v_s_199_);
lean_dec(v_d_197_);
lean_inc_ref(v_e_198_);
v_r_208_ = v_e_198_;
v_map_209_ = v_map_203_;
v_keep_210_ = v_keep_204_;
goto v___jp_207_;
}
}
}
v___jp_207_:
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
lean_inc_ref(v_r_208_);
v___x_211_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(v_map_209_, v_key_206_, v_r_208_);
v___x_212_ = lean_array_push(v_keep_210_, v_e_198_);
v___x_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_211_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v_r_208_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
return v___x_214_;
}
v___jp_215_:
{
lean_object* v_map_218_; lean_object* v_keep_219_; 
v_map_218_ = lean_ctor_get(v___y_217_, 0);
lean_inc_ref(v_map_218_);
v_keep_219_ = lean_ctor_get(v___y_217_, 1);
lean_inc_ref(v_keep_219_);
lean_dec_ref(v___y_217_);
v_r_208_ = v_r_216_;
v_map_209_ = v_map_218_;
v_keep_210_ = v_keep_219_;
goto v___jp_207_;
}
}
else
{
lean_object* v___x_333_; 
lean_dec(v_s_199_);
lean_dec(v_d_197_);
v___x_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_333_, 0, v_e_198_);
lean_ctor_set(v___x_333_, 1, v_a_200_);
return v___x_333_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0(lean_object* v_00_u03b2_334_, lean_object* v_m_335_, lean_object* v_a_336_, lean_object* v_b_337_){
_start:
{
lean_object* v___x_338_; 
v___x_338_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(v_m_335_, v_a_336_, v_b_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1(lean_object* v_00_u03b2_339_, lean_object* v_m_340_, lean_object* v_a_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(v_m_340_, v_a_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___boxed(lean_object* v_00_u03b2_343_, lean_object* v_m_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1(v_00_u03b2_343_, v_m_344_, v_a_345_);
lean_dec_ref(v_a_345_);
lean_dec_ref(v_m_344_);
return v_res_346_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0(lean_object* v_00_u03b2_347_, lean_object* v_a_348_, lean_object* v_x_349_){
_start:
{
uint8_t v___x_350_; 
v___x_350_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(v_a_348_, v_x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_351_, lean_object* v_a_352_, lean_object* v_x_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0(v_00_u03b2_351_, v_a_352_, v_x_353_);
lean_dec(v_x_353_);
lean_dec_ref(v_a_352_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1(lean_object* v_00_u03b2_356_, lean_object* v_data_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(v_data_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2(lean_object* v_00_u03b2_359_, lean_object* v_a_360_, lean_object* v_b_361_, lean_object* v_x_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(v_a_360_, v_b_361_, v_x_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4(lean_object* v_00_u03b2_364_, lean_object* v_a_365_, lean_object* v_x_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(v_a_365_, v_x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_368_, lean_object* v_a_369_, lean_object* v_x_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4(v_00_u03b2_368_, v_a_369_, v_x_370_);
lean_dec(v_x_370_);
lean_dec_ref(v_a_369_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_372_, lean_object* v_i_373_, lean_object* v_source_374_, lean_object* v_target_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(v_i_373_, v_source_374_, v_target_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_378_, v_x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_liftMemo(lean_object* v_e_381_, lean_object* v_d_382_, lean_object* v_s_383_, lean_object* v_a_384_){
_start:
{
lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_nat_dec_eq(v_d_382_, v___x_385_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; 
v___x_387_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_382_, v_e_381_, v_s_383_, v_a_384_);
return v___x_387_;
}
else
{
lean_object* v___x_388_; 
lean_dec(v_s_383_);
lean_dec(v_d_382_);
v___x_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_388_, 0, v_e_381_);
lean_ctor_set(v___x_388_, 1, v_a_384_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(lean_object* v_a_389_, lean_object* v_b_390_, lean_object* v_x_391_){
_start:
{
if (!lean_is_scalar(v_x_391_))
{
lean_object* v_key_392_; lean_object* v_value_393_; lean_object* v_tail_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_412_; 
v_key_392_ = lean_ctor_get(v_x_391_, 0);
v_value_393_ = lean_ctor_get(v_x_391_, 1);
v_tail_394_ = lean_ctor_get(v_x_391_, 2);
v_isSharedCheck_412_ = !lean_is_exclusive(v_x_391_);
if (v_isSharedCheck_412_ == 0)
{
v___x_396_ = v_x_391_;
v_isShared_397_ = v_isSharedCheck_412_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_tail_394_);
lean_inc(v_value_393_);
lean_inc(v_key_392_);
lean_dec(v_x_391_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_412_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v_fst_403_; lean_object* v_snd_404_; lean_object* v_fst_405_; lean_object* v_snd_406_; size_t v___x_407_; size_t v___x_408_; uint8_t v___x_409_; 
v_fst_403_ = lean_ctor_get(v_key_392_, 0);
v_snd_404_ = lean_ctor_get(v_key_392_, 1);
v_fst_405_ = lean_ctor_get(v_a_389_, 0);
v_snd_406_ = lean_ctor_get(v_a_389_, 1);
v___x_407_ = lean_unbox_usize(v_fst_403_);
v___x_408_ = lean_unbox_usize(v_fst_405_);
v___x_409_ = lean_usize_dec_eq(v___x_407_, v___x_408_);
if (v___x_409_ == 0)
{
goto v___jp_398_;
}
else
{
uint8_t v___x_410_; 
v___x_410_ = lean_nat_dec_eq(v_snd_404_, v_snd_406_);
if (v___x_410_ == 0)
{
goto v___jp_398_;
}
else
{
lean_object* v___x_411_; 
lean_del_object(v___x_396_);
lean_dec(v_value_393_);
lean_dec(v_key_392_);
v___x_411_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_411_, 0, v_a_389_);
lean_ctor_set(v___x_411_, 1, v_b_390_);
lean_ctor_set(v___x_411_, 2, v_tail_394_);
return v___x_411_;
}
}
v___jp_398_:
{
lean_object* v___x_399_; lean_object* v___x_401_; 
v___x_399_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_389_, v_b_390_, v_tail_394_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 2, v___x_399_);
v___x_401_ = v___x_396_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_key_392_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_value_393_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v___x_399_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
}
else
{
lean_dec(v_b_390_);
lean_dec_ref(v_a_389_);
return v_x_391_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(lean_object* v_a_413_, lean_object* v_x_414_){
_start:
{
if (!lean_is_scalar(v_x_414_))
{
lean_object* v_key_416_; lean_object* v_tail_417_; lean_object* v_fst_418_; lean_object* v_snd_419_; lean_object* v_fst_420_; lean_object* v_snd_421_; size_t v___x_422_; size_t v___x_423_; uint8_t v___x_424_; 
v_key_416_ = lean_ctor_get(v_x_414_, 0);
v_tail_417_ = lean_ctor_get(v_x_414_, 2);
v_fst_418_ = lean_ctor_get(v_key_416_, 0);
v_snd_419_ = lean_ctor_get(v_key_416_, 1);
v_fst_420_ = lean_ctor_get(v_a_413_, 0);
v_snd_421_ = lean_ctor_get(v_a_413_, 1);
v___x_422_ = lean_unbox_usize(v_fst_418_);
v___x_423_ = lean_unbox_usize(v_fst_420_);
v___x_424_ = lean_usize_dec_eq(v___x_422_, v___x_423_);
if (v___x_424_ == 0)
{
v_x_414_ = v_tail_417_;
goto _start;
}
else
{
uint8_t v___x_426_; 
v___x_426_ = lean_nat_dec_eq(v_snd_419_, v_snd_421_);
if (v___x_426_ == 0)
{
v_x_414_ = v_tail_417_;
goto _start;
}
else
{
return v___x_426_;
}
}
}
else
{
uint8_t v___x_415_; 
v___x_415_ = 0;
return v___x_415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg___boxed(lean_object* v_a_428_, lean_object* v_x_429_){
_start:
{
uint8_t v_res_430_; lean_object* v_r_431_; 
v_res_430_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_428_, v_x_429_);
lean_dec(v_x_429_);
lean_dec_ref(v_a_428_);
v_r_431_ = lean_box(v_res_430_);
return v_r_431_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(lean_object* v_x_432_, lean_object* v_x_433_){
_start:
{
if (!lean_is_scalar(v_x_433_))
{
lean_object* v_key_434_; lean_object* v_value_435_; lean_object* v_tail_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_464_; 
v_key_434_ = lean_ctor_get(v_x_433_, 0);
v_value_435_ = lean_ctor_get(v_x_433_, 1);
v_tail_436_ = lean_ctor_get(v_x_433_, 2);
v_isSharedCheck_464_ = !lean_is_exclusive(v_x_433_);
if (v_isSharedCheck_464_ == 0)
{
v___x_438_ = v_x_433_;
v_isShared_439_ = v_isSharedCheck_464_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_tail_436_);
lean_inc(v_value_435_);
lean_inc(v_key_434_);
lean_dec(v_x_433_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_464_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v_fst_440_; lean_object* v_snd_441_; lean_object* v___x_442_; size_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint64_t v___x_447_; uint64_t v___x_448_; uint64_t v_fold_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; size_t v___x_453_; size_t v___x_454_; size_t v___x_455_; size_t v___x_456_; size_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_460_; 
v_fst_440_ = lean_ctor_get(v_key_434_, 0);
v_snd_441_ = lean_ctor_get(v_key_434_, 1);
v___x_442_ = lean_array_get_size(v_x_432_);
v___x_443_ = lean_unbox_usize(v_fst_440_);
v___x_444_ = lean_usize_to_uint64(v___x_443_);
v___x_445_ = lean_uint64_of_nat(v_snd_441_);
v___x_446_ = lean_uint64_mix_hash(v___x_444_, v___x_445_);
v___x_447_ = 32ULL;
v___x_448_ = lean_uint64_shift_right(v___x_446_, v___x_447_);
v_fold_449_ = lean_uint64_xor(v___x_446_, v___x_448_);
v___x_450_ = 16ULL;
v___x_451_ = lean_uint64_shift_right(v_fold_449_, v___x_450_);
v___x_452_ = lean_uint64_xor(v_fold_449_, v___x_451_);
v___x_453_ = lean_uint64_to_usize(v___x_452_);
v___x_454_ = lean_usize_of_nat(v___x_442_);
v___x_455_ = ((size_t)1ULL);
v___x_456_ = lean_usize_sub(v___x_454_, v___x_455_);
v___x_457_ = lean_usize_land(v___x_453_, v___x_456_);
v___x_458_ = lean_array_uget_borrowed(v_x_432_, v___x_457_);
lean_inc(v___x_458_);
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 2, v___x_458_);
v___x_460_ = v___x_438_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_key_434_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_value_435_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v___x_458_);
v___x_460_ = v_reuseFailAlloc_463_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
lean_object* v___x_461_; 
v___x_461_ = lean_array_uset(v_x_432_, v___x_457_, v___x_460_);
v_x_432_ = v___x_461_;
v_x_433_ = v_tail_436_;
goto _start;
}
}
}
else
{
return v_x_432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(lean_object* v_i_465_, lean_object* v_source_466_, lean_object* v_target_467_){
_start:
{
lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_468_ = lean_array_get_size(v_source_466_);
v___x_469_ = lean_nat_dec_lt(v_i_465_, v___x_468_);
if (v___x_469_ == 0)
{
lean_dec_ref(v_source_466_);
lean_dec(v_i_465_);
return v_target_467_;
}
else
{
lean_object* v_xs_470_; lean_object* v_es_471_; lean_object* v___x_472_; lean_object* v_source_473_; lean_object* v_target_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v_xs_470_ = lean_ensure_exclusive_array(v_source_466_);
v_es_471_ = lean_array_fget_borrowed(v_xs_470_, v_i_465_);
v___x_472_ = lean_box(0);
v_source_473_ = lean_array_fset_exclusive_no_dec(v_xs_470_, v_i_465_, v___x_472_);
v_target_474_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(v_target_467_, v_es_471_);
v___x_475_ = lean_unsigned_to_nat(1u);
v___x_476_ = lean_nat_add(v_i_465_, v___x_475_);
lean_dec(v_i_465_);
v_i_465_ = v___x_476_;
v_source_466_ = v_source_473_;
v_target_467_ = v_target_474_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(lean_object* v_data_478_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v_nbuckets_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_479_ = lean_array_get_size(v_data_478_);
v___x_480_ = lean_unsigned_to_nat(2u);
v_nbuckets_481_ = lean_nat_mul(v___x_479_, v___x_480_);
v___x_482_ = lean_unsigned_to_nat(0u);
v___x_483_ = lean_box(0);
v___x_484_ = lean_mk_array(v_nbuckets_481_, v___x_483_);
v___x_485_ = lean_array_propagate_mark(v_data_478_, v___x_484_);
v___x_486_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(v___x_482_, v_data_478_, v___x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(lean_object* v_m_487_, lean_object* v_a_488_, lean_object* v_b_489_){
_start:
{
lean_object* v_size_490_; lean_object* v_buckets_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_539_; 
v_size_490_ = lean_ctor_get(v_m_487_, 0);
v_buckets_491_ = lean_ctor_get(v_m_487_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v_m_487_);
if (v_isSharedCheck_539_ == 0)
{
v___x_493_ = v_m_487_;
v_isShared_494_ = v_isSharedCheck_539_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_buckets_491_);
lean_inc(v_size_490_);
lean_dec(v_m_487_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_539_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_fst_495_; lean_object* v_snd_496_; lean_object* v___x_497_; size_t v___x_498_; uint64_t v___x_499_; uint64_t v___x_500_; uint64_t v___x_501_; uint64_t v___x_502_; uint64_t v___x_503_; uint64_t v_fold_504_; uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; size_t v___x_508_; size_t v___x_509_; size_t v___x_510_; size_t v___x_511_; size_t v___x_512_; lean_object* v_bkt_513_; uint8_t v___x_514_; 
v_fst_495_ = lean_ctor_get(v_a_488_, 0);
v_snd_496_ = lean_ctor_get(v_a_488_, 1);
v___x_497_ = lean_array_get_size(v_buckets_491_);
v___x_498_ = lean_unbox_usize(v_fst_495_);
v___x_499_ = lean_usize_to_uint64(v___x_498_);
v___x_500_ = lean_uint64_of_nat(v_snd_496_);
v___x_501_ = lean_uint64_mix_hash(v___x_499_, v___x_500_);
v___x_502_ = 32ULL;
v___x_503_ = lean_uint64_shift_right(v___x_501_, v___x_502_);
v_fold_504_ = lean_uint64_xor(v___x_501_, v___x_503_);
v___x_505_ = 16ULL;
v___x_506_ = lean_uint64_shift_right(v_fold_504_, v___x_505_);
v___x_507_ = lean_uint64_xor(v_fold_504_, v___x_506_);
v___x_508_ = lean_uint64_to_usize(v___x_507_);
v___x_509_ = lean_usize_of_nat(v___x_497_);
v___x_510_ = ((size_t)1ULL);
v___x_511_ = lean_usize_sub(v___x_509_, v___x_510_);
v___x_512_ = lean_usize_land(v___x_508_, v___x_511_);
v_bkt_513_ = lean_array_uget_borrowed(v_buckets_491_, v___x_512_);
v___x_514_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_488_, v_bkt_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v_size_x27_516_; lean_object* v___x_517_; lean_object* v_buckets_x27_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_515_ = lean_unsigned_to_nat(1u);
v_size_x27_516_ = lean_nat_add(v_size_490_, v___x_515_);
lean_dec(v_size_490_);
lean_inc(v_bkt_513_);
v___x_517_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_517_, 0, v_a_488_);
lean_ctor_set(v___x_517_, 1, v_b_489_);
lean_ctor_set(v___x_517_, 2, v_bkt_513_);
v_buckets_x27_518_ = lean_array_uset(v_buckets_491_, v___x_512_, v___x_517_);
v___x_519_ = lean_unsigned_to_nat(4u);
v___x_520_ = lean_nat_mul(v_size_x27_516_, v___x_519_);
v___x_521_ = lean_unsigned_to_nat(3u);
v___x_522_ = lean_nat_div(v___x_520_, v___x_521_);
lean_dec(v___x_520_);
v___x_523_ = lean_array_get_size(v_buckets_x27_518_);
v___x_524_ = lean_nat_dec_le(v___x_522_, v___x_523_);
lean_dec(v___x_522_);
if (v___x_524_ == 0)
{
lean_object* v_val_525_; lean_object* v___x_527_; 
v_val_525_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(v_buckets_x27_518_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v_val_525_);
lean_ctor_set(v___x_493_, 0, v_size_x27_516_);
v___x_527_ = v___x_493_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_size_x27_516_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_val_525_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
else
{
lean_object* v___x_530_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v_buckets_x27_518_);
lean_ctor_set(v___x_493_, 0, v_size_x27_516_);
v___x_530_ = v___x_493_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_size_x27_516_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_buckets_x27_518_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
}
else
{
lean_object* v___x_532_; lean_object* v_buckets_x27_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_537_; 
lean_inc(v_bkt_513_);
v___x_532_ = lean_box(0);
v_buckets_x27_533_ = lean_array_uset(v_buckets_491_, v___x_512_, v___x_532_);
v___x_534_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_488_, v_b_489_, v_bkt_513_);
v___x_535_ = lean_array_uset(v_buckets_x27_533_, v___x_512_, v___x_534_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v___x_535_);
v___x_537_ = v___x_493_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_size_490_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v___x_535_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(lean_object* v_a_540_, lean_object* v_x_541_){
_start:
{
if (!lean_is_scalar(v_x_541_))
{
lean_object* v_key_543_; lean_object* v_value_544_; lean_object* v_tail_545_; lean_object* v_fst_546_; lean_object* v_snd_547_; lean_object* v_fst_548_; lean_object* v_snd_549_; size_t v___x_550_; size_t v___x_551_; uint8_t v___x_552_; 
v_key_543_ = lean_ctor_get(v_x_541_, 0);
v_value_544_ = lean_ctor_get(v_x_541_, 1);
v_tail_545_ = lean_ctor_get(v_x_541_, 2);
v_fst_546_ = lean_ctor_get(v_key_543_, 0);
v_snd_547_ = lean_ctor_get(v_key_543_, 1);
v_fst_548_ = lean_ctor_get(v_a_540_, 0);
v_snd_549_ = lean_ctor_get(v_a_540_, 1);
v___x_550_ = lean_unbox_usize(v_fst_546_);
v___x_551_ = lean_unbox_usize(v_fst_548_);
v___x_552_ = lean_usize_dec_eq(v___x_550_, v___x_551_);
if (v___x_552_ == 0)
{
v_x_541_ = v_tail_545_;
goto _start;
}
else
{
uint8_t v___x_554_; 
v___x_554_ = lean_nat_dec_eq(v_snd_547_, v_snd_549_);
if (v___x_554_ == 0)
{
v_x_541_ = v_tail_545_;
goto _start;
}
else
{
lean_object* v___x_556_; 
lean_inc(v_value_544_);
v___x_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_556_, 0, v_value_544_);
return v___x_556_;
}
}
}
else
{
lean_object* v___x_542_; 
v___x_542_ = lean_box(0);
return v___x_542_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg___boxed(lean_object* v_a_557_, lean_object* v_x_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_557_, v_x_558_);
lean_dec(v_x_558_);
lean_dec_ref(v_a_557_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(lean_object* v_m_560_, lean_object* v_a_561_){
_start:
{
lean_object* v_buckets_562_; lean_object* v_fst_563_; lean_object* v_snd_564_; lean_object* v___x_565_; size_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v_fold_572_; uint64_t v___x_573_; uint64_t v___x_574_; uint64_t v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v_buckets_562_ = lean_ctor_get(v_m_560_, 1);
v_fst_563_ = lean_ctor_get(v_a_561_, 0);
v_snd_564_ = lean_ctor_get(v_a_561_, 1);
v___x_565_ = lean_array_get_size(v_buckets_562_);
v___x_566_ = lean_unbox_usize(v_fst_563_);
v___x_567_ = lean_usize_to_uint64(v___x_566_);
v___x_568_ = lean_uint64_of_nat(v_snd_564_);
v___x_569_ = lean_uint64_mix_hash(v___x_567_, v___x_568_);
v___x_570_ = 32ULL;
v___x_571_ = lean_uint64_shift_right(v___x_569_, v___x_570_);
v_fold_572_ = lean_uint64_xor(v___x_569_, v___x_571_);
v___x_573_ = 16ULL;
v___x_574_ = lean_uint64_shift_right(v_fold_572_, v___x_573_);
v___x_575_ = lean_uint64_xor(v_fold_572_, v___x_574_);
v___x_576_ = lean_uint64_to_usize(v___x_575_);
v___x_577_ = lean_usize_of_nat(v___x_565_);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_sub(v___x_577_, v___x_578_);
v___x_580_ = lean_usize_land(v___x_576_, v___x_579_);
v___x_581_ = lean_array_uget_borrowed(v_buckets_562_, v___x_580_);
v___x_582_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_561_, v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg___boxed(lean_object* v_m_583_, lean_object* v_a_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_m_583_, v_a_584_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_m_583_);
return v_res_585_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(lean_object* v_as_586_, size_t v_i_587_, size_t v_stop_588_){
_start:
{
uint8_t v___x_589_; 
v___x_589_ = lean_usize_dec_eq(v_i_587_, v_stop_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_590_ = lean_array_uget_borrowed(v_as_586_, v_i_587_);
v___x_591_ = l_Lean_Expr_hasLooseBVars(v___x_590_);
if (v___x_591_ == 0)
{
size_t v___x_592_; size_t v___x_593_; 
v___x_592_ = ((size_t)1ULL);
v___x_593_ = lean_usize_add(v_i_587_, v___x_592_);
v_i_587_ = v___x_593_;
goto _start;
}
else
{
return v___x_591_;
}
}
else
{
uint8_t v___x_595_; 
v___x_595_ = 0;
return v___x_595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4___boxed(lean_object* v_as_596_, lean_object* v_i_597_, lean_object* v_stop_598_){
_start:
{
size_t v_i_boxed_599_; size_t v_stop_boxed_600_; uint8_t v_res_601_; lean_object* v_r_602_; 
v_i_boxed_599_ = lean_unbox_usize(v_i_597_);
lean_dec(v_i_597_);
v_stop_boxed_600_ = lean_unbox_usize(v_stop_598_);
lean_dec(v_stop_598_);
v_res_601_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(v_as_596_, v_i_boxed_599_, v_stop_boxed_600_);
lean_dec_ref(v_as_596_);
v_r_602_ = lean_box(v_res_601_);
return v_r_602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(lean_object* v___x_603_, lean_object* v_a_604_, lean_object* v___y_605_){
_start:
{
lean_object* v_fst_606_; lean_object* v_snd_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_632_; 
v_fst_606_ = lean_ctor_get(v_a_604_, 0);
v_snd_607_ = lean_ctor_get(v_a_604_, 1);
v_isSharedCheck_632_ = !lean_is_exclusive(v_a_604_);
if (v_isSharedCheck_632_ == 0)
{
v___x_609_ = v_a_604_;
v_isShared_610_ = v_isSharedCheck_632_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_snd_607_);
lean_inc(v_fst_606_);
lean_dec(v_a_604_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_632_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
uint8_t v___x_611_; 
v___x_611_ = lean_nat_dec_le(v___x_603_, v_snd_607_);
if (v___x_611_ == 0)
{
switch(lean_obj_tag(v_fst_606_))
{
case 6:
{
lean_object* v_body_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_616_; 
v_body_612_ = lean_ctor_get(v_fst_606_, 2);
lean_inc_ref(v_body_612_);
lean_dec_ref_known(v_fst_606_, 3);
v___x_613_ = lean_unsigned_to_nat(1u);
v___x_614_ = lean_nat_add(v_snd_607_, v___x_613_);
lean_dec(v_snd_607_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v___x_614_);
lean_ctor_set(v___x_609_, 0, v_body_612_);
v___x_616_ = v___x_609_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_body_612_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v___x_614_);
v___x_616_ = v_reuseFailAlloc_618_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
v_a_604_ = v___x_616_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_619_; lean_object* v___x_621_; 
v_expr_619_ = lean_ctor_get(v_fst_606_, 1);
lean_inc_ref(v_expr_619_);
lean_dec_ref_known(v_fst_606_, 2);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v_expr_619_);
v___x_621_ = v___x_609_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v_expr_619_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_snd_607_);
v___x_621_ = v_reuseFailAlloc_623_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
v_a_604_ = v___x_621_;
goto _start;
}
}
default: 
{
lean_object* v___x_625_; 
if (v_isShared_610_ == 0)
{
v___x_625_ = v___x_609_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_fst_606_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_snd_607_);
v___x_625_ = v_reuseFailAlloc_627_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_626_; 
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v___y_605_);
return v___x_626_;
}
}
}
}
else
{
lean_object* v___x_629_; 
if (v_isShared_610_ == 0)
{
v___x_629_ = v___x_609_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_fst_606_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_snd_607_);
v___x_629_ = v_reuseFailAlloc_631_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
lean_object* v___x_630_; 
v___x_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v___y_605_);
return v___x_630_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg___boxed(lean_object* v___x_633_, lean_object* v_a_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(v___x_633_, v_a_634_, v___y_635_);
lean_dec(v___x_633_);
return v_res_636_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_637_ = lean_box(0);
v___x_638_ = lean_unsigned_to_nat(16u);
v___x_639_ = lean_mk_array(v___x_638_, v___x_637_);
return v___x_639_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1(void){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_640_ = lean_obj_once(&l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0, &l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0_once, _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0);
v___x_641_ = lean_unsigned_to_nat(0u);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
lean_ctor_set(v___x_642_, 1, v___x_640_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(lean_object* v_subst_643_, uint8_t v_betaHead_644_, lean_object* v_off_645_, size_t v_sz_646_, size_t v_i_647_, lean_object* v_bs_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
uint8_t v___x_651_; 
v___x_651_ = lean_usize_dec_lt(v_i_647_, v_sz_646_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; 
lean_dec(v_off_645_);
v___x_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_652_, 0, v_bs_648_);
lean_ctor_set(v___x_652_, 1, v___y_649_);
v___x_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
lean_ctor_set(v___x_653_, 1, v___y_650_);
return v___x_653_;
}
else
{
lean_object* v_v_654_; lean_object* v___x_655_; lean_object* v_fst_656_; lean_object* v_snd_657_; lean_object* v_fst_658_; lean_object* v_snd_659_; lean_object* v___x_660_; lean_object* v_bs_x27_661_; size_t v___x_662_; size_t v___x_663_; lean_object* v___x_664_; 
v_v_654_ = lean_array_uget_borrowed(v_bs_648_, v_i_647_);
lean_inc(v_off_645_);
lean_inc(v_v_654_);
v___x_655_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_643_, v_betaHead_644_, v_v_654_, v_off_645_, v___y_649_, v___y_650_);
v_fst_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_fst_656_);
v_snd_657_ = lean_ctor_get(v___x_655_, 1);
lean_inc(v_snd_657_);
lean_dec_ref(v___x_655_);
v_fst_658_ = lean_ctor_get(v_fst_656_, 0);
lean_inc(v_fst_658_);
v_snd_659_ = lean_ctor_get(v_fst_656_, 1);
lean_inc(v_snd_659_);
lean_dec(v_fst_656_);
v___x_660_ = lean_unsigned_to_nat(0u);
v_bs_x27_661_ = lean_array_uset(v_bs_648_, v_i_647_, v___x_660_);
v___x_662_ = ((size_t)1ULL);
v___x_663_ = lean_usize_add(v_i_647_, v___x_662_);
v___x_664_ = lean_array_uset(v_bs_x27_661_, v_i_647_, v_fst_658_);
v_i_647_ = v___x_663_;
v_bs_648_ = v___x_664_;
v___y_649_ = v_snd_659_;
v___y_650_ = v_snd_657_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_betaMemo(lean_object* v_f_666_, lean_object* v_args_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_k_672_; lean_object* v___x_673_; uint8_t v___x_674_; 
v_k_672_ = lean_unsigned_to_nat(0u);
v___x_673_ = lean_array_get_size(v_args_667_);
v___x_674_ = lean_nat_dec_lt(v_k_672_, v___x_673_);
if (v___x_674_ == 0)
{
goto v___jp_669_;
}
else
{
if (v___x_674_ == 0)
{
goto v___jp_669_;
}
else
{
size_t v___x_675_; size_t v___x_676_; uint8_t v___x_677_; 
v___x_675_ = ((size_t)0ULL);
v___x_676_ = lean_usize_of_nat(v___x_673_);
v___x_677_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(v_args_667_, v___x_675_, v___x_676_);
if (v___x_677_ == 0)
{
goto v___jp_669_;
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v_fst_680_; lean_object* v_snd_681_; lean_object* v_fst_682_; lean_object* v_snd_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_705_; 
lean_inc_ref(v_f_666_);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v_f_666_);
lean_ctor_set(v___x_678_, 1, v_k_672_);
v___x_679_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(v___x_673_, v___x_678_, v_a_668_);
v_fst_680_ = lean_ctor_get(v___x_679_, 0);
lean_inc(v_fst_680_);
v_snd_681_ = lean_ctor_get(v___x_679_, 1);
lean_inc(v_snd_681_);
lean_dec_ref(v___x_679_);
v_fst_682_ = lean_ctor_get(v_fst_680_, 0);
v_snd_683_ = lean_ctor_get(v_fst_680_, 1);
v_isSharedCheck_705_ = !lean_is_exclusive(v_fst_680_);
if (v_isSharedCheck_705_ == 0)
{
v___x_685_ = v_fst_680_;
v_isShared_686_ = v_isSharedCheck_705_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_snd_683_);
lean_inc(v_fst_682_);
lean_dec(v_fst_680_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_705_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
uint8_t v___x_687_; 
v___x_687_ = lean_nat_dec_eq(v_snd_683_, v_k_672_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v_fst_690_; lean_object* v_snd_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_700_; 
lean_del_object(v___x_685_);
lean_dec_ref(v_f_666_);
lean_inc(v_snd_683_);
v___x_688_ = l_Array_extract___redArg(v_args_667_, v_k_672_, v_snd_683_);
v___x_689_ = l_Lean_Elab_RawTerm_instantiateRevMemo(v_fst_682_, v___x_688_, v___x_687_, v_snd_681_);
lean_dec_ref(v___x_688_);
v_fst_690_ = lean_ctor_get(v___x_689_, 0);
v_snd_691_ = lean_ctor_get(v___x_689_, 1);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_700_ == 0)
{
v___x_693_ = v___x_689_;
v_isShared_694_ = v_isSharedCheck_700_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_snd_691_);
lean_inc(v_fst_690_);
lean_dec(v___x_689_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_700_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_695_ = l_Array_extract___redArg(v_args_667_, v_snd_683_, v___x_673_);
lean_dec_ref(v_args_667_);
v___x_696_ = l_Lean_mkAppN(v_fst_690_, v___x_695_);
lean_dec_ref(v___x_695_);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 0, v___x_696_);
v___x_698_ = v___x_693_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_snd_691_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_703_; 
lean_dec(v_snd_683_);
lean_dec(v_fst_682_);
v___x_701_ = l_Lean_mkAppN(v_f_666_, v_args_667_);
lean_dec_ref(v_args_667_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 1, v_snd_681_);
lean_ctor_set(v___x_685_, 0, v___x_701_);
v___x_703_ = v___x_685_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_snd_681_);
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
}
}
v___jp_669_:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = l_Lean_Expr_beta(v_f_666_, v_args_667_);
v___x_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
lean_ctor_set(v___x_671_, 1, v_a_668_);
return v___x_671_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(lean_object* v_subst_708_, uint8_t v_betaHead_709_, lean_object* v_e_710_, lean_object* v_off_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_714_ = l_Lean_Expr_looseBVarRange(v_e_710_);
v___x_715_ = lean_nat_dec_le(v___x_714_, v_off_711_);
lean_dec(v___x_714_);
if (v___x_715_ == 0)
{
size_t v___x_716_; lean_object* v___x_717_; lean_object* v_key_718_; lean_object* v_r_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___x_726_; 
v___x_716_ = lean_ptr_addr(v_e_710_);
v___x_717_ = lean_box_usize(v___x_716_);
lean_inc(v_off_711_);
v_key_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_718_, 0, v___x_717_);
lean_ctor_set(v_key_718_, 1, v_off_711_);
v___x_726_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_a_712_, v_key_718_);
if (lean_obj_tag(v___x_726_) == 1)
{
lean_object* v_val_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
lean_dec_ref_known(v_key_718_, 2);
lean_dec(v_off_711_);
lean_dec_ref(v_e_710_);
v_val_727_ = lean_ctor_get(v___x_726_, 0);
lean_inc(v_val_727_);
lean_dec_ref_known(v___x_726_, 1);
v___x_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_728_, 0, v_val_727_);
lean_ctor_set(v___x_728_, 1, v_a_712_);
v___x_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
lean_ctor_set(v___x_729_, 1, v_a_713_);
return v___x_729_;
}
else
{
lean_object* v___x_730_; 
lean_dec(v___x_726_);
v___x_730_ = lean_array_get_size(v_subst_708_);
switch(lean_ptr_tag(v_e_710_))
{
case 0:
{
lean_object* v_deBruijnIndex_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v_deBruijnIndex_731_ = lean_ctor_get(v_e_710_, 0);
lean_inc(v_deBruijnIndex_731_);
lean_dec_ref_known(v_e_710_, 1);
v___x_732_ = lean_nat_sub(v_deBruijnIndex_731_, v_off_711_);
v___x_733_ = lean_nat_dec_lt(v___x_732_, v___x_730_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; 
lean_dec(v___x_732_);
lean_dec(v_off_711_);
v___x_734_ = lean_nat_sub(v_deBruijnIndex_731_, v___x_730_);
lean_dec(v_deBruijnIndex_731_);
v___x_735_ = l_Lean_mkBVar(v___x_734_);
v_r_720_ = v___x_735_;
v___y_721_ = v_a_712_;
v___y_722_ = v_a_713_;
goto v___jp_719_;
}
else
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v_fst_743_; lean_object* v_snd_744_; 
lean_dec(v_deBruijnIndex_731_);
v___x_736_ = l_Lean_instInhabitedExpr;
v___x_737_ = lean_unsigned_to_nat(1u);
v___x_738_ = lean_nat_sub(v___x_730_, v___x_737_);
v___x_739_ = lean_nat_sub(v___x_738_, v___x_732_);
lean_dec(v___x_732_);
lean_dec(v___x_738_);
v___x_740_ = lean_array_get_borrowed(v___x_736_, v_subst_708_, v___x_739_);
lean_dec(v___x_739_);
v___x_741_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_740_);
v___x_742_ = l_Lean_Elab_RawTerm_liftMemo(v___x_740_, v_off_711_, v___x_741_, v_a_713_);
v_fst_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_fst_743_);
v_snd_744_ = lean_ctor_get(v___x_742_, 1);
lean_inc(v_snd_744_);
lean_dec_ref(v___x_742_);
v_r_720_ = v_fst_743_;
v___y_721_ = v_a_712_;
v___y_722_ = v_snd_744_;
goto v___jp_719_;
}
}
case 5:
{
lean_object* v_fn_745_; lean_object* v_arg_746_; lean_object* v___y_748_; lean_object* v___y_749_; 
v_fn_745_ = lean_ctor_get(v_e_710_, 0);
v_arg_746_ = lean_ctor_get(v_e_710_, 1);
if (v_betaHead_709_ == 0)
{
v___y_748_ = v_a_712_;
v___y_749_ = v_a_713_;
goto v___jp_747_;
}
else
{
lean_object* v___x_768_; 
v___x_768_ = l_Lean_Expr_getAppFn(v_e_710_);
if (lean_ptr_tag(v___x_768_) == 0)
{
lean_object* v_deBruijnIndex_769_; uint8_t v___x_770_; 
v_deBruijnIndex_769_ = lean_ctor_get(v___x_768_, 0);
v___x_770_ = lean_nat_dec_le(v_off_711_, v_deBruijnIndex_769_);
if (v___x_770_ == 0)
{
lean_dec_ref_known(v___x_768_, 1);
v___y_748_ = v_a_712_;
v___y_749_ = v_a_713_;
goto v___jp_747_;
}
else
{
lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_771_ = lean_nat_sub(v_deBruijnIndex_769_, v_off_711_);
v___x_772_ = lean_nat_dec_lt(v___x_771_, v___x_730_);
lean_dec(v___x_771_);
if (v___x_772_ == 0)
{
lean_dec_ref_known(v___x_768_, 1);
v___y_748_ = v_a_712_;
v___y_749_ = v_a_713_;
goto v___jp_747_;
}
else
{
lean_object* v___x_773_; lean_object* v_fst_774_; lean_object* v_snd_775_; lean_object* v_fst_776_; lean_object* v_snd_777_; lean_object* v___y_779_; uint8_t v___x_790_; 
lean_inc(v_off_711_);
v___x_773_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v___x_768_, v_off_711_, v_a_712_, v_a_713_);
v_fst_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_fst_774_);
v_snd_775_ = lean_ctor_get(v___x_773_, 1);
lean_inc(v_snd_775_);
lean_dec_ref(v___x_773_);
v_fst_776_ = lean_ctor_get(v_fst_774_, 0);
lean_inc(v_fst_776_);
v_snd_777_ = lean_ctor_get(v_fst_774_, 1);
lean_inc(v_snd_777_);
lean_dec(v_fst_774_);
v___x_790_ = l_Lean_Expr_isLambda(v_fst_776_);
if (v___x_790_ == 0)
{
lean_dec(v_fst_776_);
v___y_748_ = v_snd_777_;
v___y_749_ = v_snd_775_;
goto v___jp_747_;
}
else
{
uint8_t v___x_791_; 
v___x_791_ = l_Lean_Expr_isApp(v_e_710_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; 
lean_dec_ref_known(v_e_710_, 2);
v___x_792_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0));
v___y_779_ = v___x_792_;
goto v___jp_778_;
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = l_Lean_Expr_getAppNumArgs(v_e_710_);
v___x_794_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_793_, v_e_710_);
lean_dec_ref_known(v_e_710_, 2);
lean_dec(v___x_793_);
v___y_779_ = v___x_794_;
goto v___jp_778_;
}
}
v___jp_778_:
{
size_t v_sz_780_; size_t v___x_781_; lean_object* v___x_782_; lean_object* v_fst_783_; lean_object* v_snd_784_; lean_object* v_fst_785_; lean_object* v_snd_786_; lean_object* v___x_787_; lean_object* v_fst_788_; lean_object* v_snd_789_; 
v_sz_780_ = lean_array_size(v___y_779_);
v___x_781_ = ((size_t)0ULL);
v___x_782_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(v_subst_708_, v_betaHead_709_, v_off_711_, v_sz_780_, v___x_781_, v___y_779_, v_snd_777_, v_snd_775_);
v_fst_783_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_fst_783_);
v_snd_784_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_snd_784_);
lean_dec_ref(v___x_782_);
v_fst_785_ = lean_ctor_get(v_fst_783_, 0);
lean_inc(v_fst_785_);
v_snd_786_ = lean_ctor_get(v_fst_783_, 1);
lean_inc(v_snd_786_);
lean_dec(v_fst_783_);
v___x_787_ = l_Lean_Elab_RawTerm_betaMemo(v_fst_776_, v_fst_785_, v_snd_784_);
v_fst_788_ = lean_ctor_get(v___x_787_, 0);
lean_inc(v_fst_788_);
v_snd_789_ = lean_ctor_get(v___x_787_, 1);
lean_inc(v_snd_789_);
lean_dec_ref(v___x_787_);
v_r_720_ = v_fst_788_;
v___y_721_ = v_snd_786_;
v___y_722_ = v_snd_789_;
goto v___jp_719_;
}
}
}
}
else
{
lean_dec_ref(v___x_768_);
v___y_748_ = v_a_712_;
v___y_749_ = v_a_713_;
goto v___jp_747_;
}
}
v___jp_747_:
{
lean_object* v___x_750_; lean_object* v_fst_751_; lean_object* v_snd_752_; lean_object* v_fst_753_; lean_object* v_snd_754_; lean_object* v___x_755_; lean_object* v_fst_756_; lean_object* v_snd_757_; lean_object* v_fst_758_; lean_object* v_snd_759_; size_t v___x_760_; size_t v___x_761_; uint8_t v___x_762_; 
lean_inc(v_off_711_);
lean_inc_ref(v_fn_745_);
v___x_750_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_fn_745_, v_off_711_, v___y_748_, v___y_749_);
v_fst_751_ = lean_ctor_get(v___x_750_, 0);
lean_inc(v_fst_751_);
v_snd_752_ = lean_ctor_get(v___x_750_, 1);
lean_inc(v_snd_752_);
lean_dec_ref(v___x_750_);
v_fst_753_ = lean_ctor_get(v_fst_751_, 0);
lean_inc(v_fst_753_);
v_snd_754_ = lean_ctor_get(v_fst_751_, 1);
lean_inc(v_snd_754_);
lean_dec(v_fst_751_);
lean_inc_ref(v_arg_746_);
v___x_755_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_arg_746_, v_off_711_, v_snd_754_, v_snd_752_);
v_fst_756_ = lean_ctor_get(v___x_755_, 0);
lean_inc(v_fst_756_);
v_snd_757_ = lean_ctor_get(v___x_755_, 1);
lean_inc(v_snd_757_);
lean_dec_ref(v___x_755_);
v_fst_758_ = lean_ctor_get(v_fst_756_, 0);
lean_inc(v_fst_758_);
v_snd_759_ = lean_ctor_get(v_fst_756_, 1);
lean_inc(v_snd_759_);
lean_dec(v_fst_756_);
v___x_760_ = lean_ptr_addr(v_fn_745_);
v___x_761_ = lean_ptr_addr(v_fst_753_);
v___x_762_ = lean_usize_dec_eq(v___x_760_, v___x_761_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; 
lean_dec_ref_known(v_e_710_, 2);
v___x_763_ = l_Lean_Expr_app___override(v_fst_753_, v_fst_758_);
v_r_720_ = v___x_763_;
v___y_721_ = v_snd_759_;
v___y_722_ = v_snd_757_;
goto v___jp_719_;
}
else
{
size_t v___x_764_; size_t v___x_765_; uint8_t v___x_766_; 
v___x_764_ = lean_ptr_addr(v_arg_746_);
v___x_765_ = lean_ptr_addr(v_fst_758_);
v___x_766_ = lean_usize_dec_eq(v___x_764_, v___x_765_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; 
lean_dec_ref_known(v_e_710_, 2);
v___x_767_ = l_Lean_Expr_app___override(v_fst_753_, v_fst_758_);
v_r_720_ = v___x_767_;
v___y_721_ = v_snd_759_;
v___y_722_ = v_snd_757_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_758_);
lean_dec(v_fst_753_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_759_;
v___y_722_ = v_snd_757_;
goto v___jp_719_;
}
}
}
}
case 6:
{
lean_object* v_binderName_795_; lean_object* v_binderType_796_; lean_object* v_body_797_; uint8_t v_binderInfo_798_; lean_object* v___x_799_; lean_object* v_fst_800_; lean_object* v_snd_801_; lean_object* v_fst_802_; lean_object* v_snd_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v_fst_807_; lean_object* v_snd_808_; lean_object* v_fst_809_; lean_object* v_snd_810_; size_t v___x_811_; size_t v___x_812_; uint8_t v___x_813_; 
v_binderName_795_ = lean_ctor_get(v_e_710_, 0);
v_binderType_796_ = lean_ctor_get(v_e_710_, 1);
v_body_797_ = lean_ctor_get(v_e_710_, 2);
v_binderInfo_798_ = lean_ctor_get_uint8(v_e_710_, sizeof(void*)*3 + 8);
lean_inc(v_off_711_);
lean_inc_ref(v_binderType_796_);
v___x_799_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_binderType_796_, v_off_711_, v_a_712_, v_a_713_);
v_fst_800_ = lean_ctor_get(v___x_799_, 0);
lean_inc(v_fst_800_);
v_snd_801_ = lean_ctor_get(v___x_799_, 1);
lean_inc(v_snd_801_);
lean_dec_ref(v___x_799_);
v_fst_802_ = lean_ctor_get(v_fst_800_, 0);
lean_inc(v_fst_802_);
v_snd_803_ = lean_ctor_get(v_fst_800_, 1);
lean_inc(v_snd_803_);
lean_dec(v_fst_800_);
v___x_804_ = lean_unsigned_to_nat(1u);
v___x_805_ = lean_nat_add(v_off_711_, v___x_804_);
lean_dec(v_off_711_);
lean_inc_ref(v_body_797_);
v___x_806_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_body_797_, v___x_805_, v_snd_803_, v_snd_801_);
v_fst_807_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_fst_807_);
v_snd_808_ = lean_ctor_get(v___x_806_, 1);
lean_inc(v_snd_808_);
lean_dec_ref(v___x_806_);
v_fst_809_ = lean_ctor_get(v_fst_807_, 0);
lean_inc(v_fst_809_);
v_snd_810_ = lean_ctor_get(v_fst_807_, 1);
lean_inc(v_snd_810_);
lean_dec(v_fst_807_);
v___x_811_ = lean_ptr_addr(v_binderType_796_);
v___x_812_ = lean_ptr_addr(v_fst_802_);
v___x_813_ = lean_usize_dec_eq(v___x_811_, v___x_812_);
if (v___x_813_ == 0)
{
lean_object* v___x_814_; 
lean_inc(v_binderName_795_);
lean_dec_ref_known(v_e_710_, 3);
v___x_814_ = l_Lean_Expr_lam___override(v_binderName_795_, v_fst_802_, v_fst_809_, v_binderInfo_798_);
v_r_720_ = v___x_814_;
v___y_721_ = v_snd_810_;
v___y_722_ = v_snd_808_;
goto v___jp_719_;
}
else
{
size_t v___x_815_; size_t v___x_816_; uint8_t v___x_817_; 
v___x_815_ = lean_ptr_addr(v_body_797_);
v___x_816_ = lean_ptr_addr(v_fst_809_);
v___x_817_ = lean_usize_dec_eq(v___x_815_, v___x_816_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; 
lean_inc(v_binderName_795_);
lean_dec_ref_known(v_e_710_, 3);
v___x_818_ = l_Lean_Expr_lam___override(v_binderName_795_, v_fst_802_, v_fst_809_, v_binderInfo_798_);
v_r_720_ = v___x_818_;
v___y_721_ = v_snd_810_;
v___y_722_ = v_snd_808_;
goto v___jp_719_;
}
else
{
uint8_t v___x_819_; 
v___x_819_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_798_, v_binderInfo_798_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; 
lean_inc(v_binderName_795_);
lean_dec_ref_known(v_e_710_, 3);
v___x_820_ = l_Lean_Expr_lam___override(v_binderName_795_, v_fst_802_, v_fst_809_, v_binderInfo_798_);
v_r_720_ = v___x_820_;
v___y_721_ = v_snd_810_;
v___y_722_ = v_snd_808_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_809_);
lean_dec(v_fst_802_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_810_;
v___y_722_ = v_snd_808_;
goto v___jp_719_;
}
}
}
}
case 7:
{
lean_object* v_binderName_821_; lean_object* v_binderType_822_; lean_object* v_body_823_; uint8_t v_binderInfo_824_; lean_object* v___x_825_; lean_object* v_fst_826_; lean_object* v_snd_827_; lean_object* v_fst_828_; lean_object* v_snd_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v_fst_833_; lean_object* v_snd_834_; lean_object* v_fst_835_; lean_object* v_snd_836_; size_t v___x_837_; size_t v___x_838_; uint8_t v___x_839_; 
v_binderName_821_ = lean_ctor_get(v_e_710_, 0);
v_binderType_822_ = lean_ctor_get(v_e_710_, 1);
v_body_823_ = lean_ctor_get(v_e_710_, 2);
v_binderInfo_824_ = lean_ctor_get_uint8(v_e_710_, sizeof(void*)*3 + 8);
lean_inc(v_off_711_);
lean_inc_ref(v_binderType_822_);
v___x_825_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_binderType_822_, v_off_711_, v_a_712_, v_a_713_);
v_fst_826_ = lean_ctor_get(v___x_825_, 0);
lean_inc(v_fst_826_);
v_snd_827_ = lean_ctor_get(v___x_825_, 1);
lean_inc(v_snd_827_);
lean_dec_ref(v___x_825_);
v_fst_828_ = lean_ctor_get(v_fst_826_, 0);
lean_inc(v_fst_828_);
v_snd_829_ = lean_ctor_get(v_fst_826_, 1);
lean_inc(v_snd_829_);
lean_dec(v_fst_826_);
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_nat_add(v_off_711_, v___x_830_);
lean_dec(v_off_711_);
lean_inc_ref(v_body_823_);
v___x_832_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_body_823_, v___x_831_, v_snd_829_, v_snd_827_);
v_fst_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_fst_833_);
v_snd_834_ = lean_ctor_get(v___x_832_, 1);
lean_inc(v_snd_834_);
lean_dec_ref(v___x_832_);
v_fst_835_ = lean_ctor_get(v_fst_833_, 0);
lean_inc(v_fst_835_);
v_snd_836_ = lean_ctor_get(v_fst_833_, 1);
lean_inc(v_snd_836_);
lean_dec(v_fst_833_);
v___x_837_ = lean_ptr_addr(v_binderType_822_);
v___x_838_ = lean_ptr_addr(v_fst_828_);
v___x_839_ = lean_usize_dec_eq(v___x_837_, v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
lean_inc(v_binderName_821_);
lean_dec_ref_known(v_e_710_, 3);
v___x_840_ = l_Lean_Expr_forallE___override(v_binderName_821_, v_fst_828_, v_fst_835_, v_binderInfo_824_);
v_r_720_ = v___x_840_;
v___y_721_ = v_snd_836_;
v___y_722_ = v_snd_834_;
goto v___jp_719_;
}
else
{
size_t v___x_841_; size_t v___x_842_; uint8_t v___x_843_; 
v___x_841_ = lean_ptr_addr(v_body_823_);
v___x_842_ = lean_ptr_addr(v_fst_835_);
v___x_843_ = lean_usize_dec_eq(v___x_841_, v___x_842_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; 
lean_inc(v_binderName_821_);
lean_dec_ref_known(v_e_710_, 3);
v___x_844_ = l_Lean_Expr_forallE___override(v_binderName_821_, v_fst_828_, v_fst_835_, v_binderInfo_824_);
v_r_720_ = v___x_844_;
v___y_721_ = v_snd_836_;
v___y_722_ = v_snd_834_;
goto v___jp_719_;
}
else
{
uint8_t v___x_845_; 
v___x_845_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_824_, v_binderInfo_824_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; 
lean_inc(v_binderName_821_);
lean_dec_ref_known(v_e_710_, 3);
v___x_846_ = l_Lean_Expr_forallE___override(v_binderName_821_, v_fst_828_, v_fst_835_, v_binderInfo_824_);
v_r_720_ = v___x_846_;
v___y_721_ = v_snd_836_;
v___y_722_ = v_snd_834_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_835_);
lean_dec(v_fst_828_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_836_;
v___y_722_ = v_snd_834_;
goto v___jp_719_;
}
}
}
}
case 8:
{
lean_object* v_declName_847_; lean_object* v_type_848_; lean_object* v_value_849_; lean_object* v_body_850_; uint8_t v_nondep_851_; lean_object* v___x_852_; lean_object* v_fst_853_; lean_object* v_snd_854_; lean_object* v_fst_855_; lean_object* v_snd_856_; lean_object* v___x_857_; lean_object* v_fst_858_; lean_object* v_snd_859_; lean_object* v_fst_860_; lean_object* v_snd_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v_fst_865_; lean_object* v_snd_866_; lean_object* v_fst_867_; lean_object* v_snd_868_; size_t v___x_869_; size_t v___x_870_; uint8_t v___x_871_; 
v_declName_847_ = lean_ctor_get(v_e_710_, 0);
v_type_848_ = lean_ctor_get(v_e_710_, 1);
v_value_849_ = lean_ctor_get(v_e_710_, 2);
v_body_850_ = lean_ctor_get(v_e_710_, 3);
v_nondep_851_ = lean_ctor_get_uint8(v_e_710_, sizeof(void*)*4 + 8);
lean_inc_n(v_off_711_, 2);
lean_inc_ref(v_type_848_);
v___x_852_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_type_848_, v_off_711_, v_a_712_, v_a_713_);
v_fst_853_ = lean_ctor_get(v___x_852_, 0);
lean_inc(v_fst_853_);
v_snd_854_ = lean_ctor_get(v___x_852_, 1);
lean_inc(v_snd_854_);
lean_dec_ref(v___x_852_);
v_fst_855_ = lean_ctor_get(v_fst_853_, 0);
lean_inc(v_fst_855_);
v_snd_856_ = lean_ctor_get(v_fst_853_, 1);
lean_inc(v_snd_856_);
lean_dec(v_fst_853_);
lean_inc_ref(v_value_849_);
v___x_857_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_value_849_, v_off_711_, v_snd_856_, v_snd_854_);
v_fst_858_ = lean_ctor_get(v___x_857_, 0);
lean_inc(v_fst_858_);
v_snd_859_ = lean_ctor_get(v___x_857_, 1);
lean_inc(v_snd_859_);
lean_dec_ref(v___x_857_);
v_fst_860_ = lean_ctor_get(v_fst_858_, 0);
lean_inc(v_fst_860_);
v_snd_861_ = lean_ctor_get(v_fst_858_, 1);
lean_inc(v_snd_861_);
lean_dec(v_fst_858_);
v___x_862_ = lean_unsigned_to_nat(1u);
v___x_863_ = lean_nat_add(v_off_711_, v___x_862_);
lean_dec(v_off_711_);
lean_inc_ref(v_body_850_);
v___x_864_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_body_850_, v___x_863_, v_snd_861_, v_snd_859_);
v_fst_865_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_fst_865_);
v_snd_866_ = lean_ctor_get(v___x_864_, 1);
lean_inc(v_snd_866_);
lean_dec_ref(v___x_864_);
v_fst_867_ = lean_ctor_get(v_fst_865_, 0);
lean_inc(v_fst_867_);
v_snd_868_ = lean_ctor_get(v_fst_865_, 1);
lean_inc(v_snd_868_);
lean_dec(v_fst_865_);
v___x_869_ = lean_ptr_addr(v_type_848_);
v___x_870_ = lean_ptr_addr(v_fst_855_);
v___x_871_ = lean_usize_dec_eq(v___x_869_, v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
lean_inc(v_declName_847_);
lean_dec_ref_known(v_e_710_, 4);
v___x_872_ = l_Lean_Expr_letE___override(v_declName_847_, v_fst_855_, v_fst_860_, v_fst_867_, v_nondep_851_);
v_r_720_ = v___x_872_;
v___y_721_ = v_snd_868_;
v___y_722_ = v_snd_866_;
goto v___jp_719_;
}
else
{
size_t v___x_873_; size_t v___x_874_; uint8_t v___x_875_; 
v___x_873_ = lean_ptr_addr(v_value_849_);
v___x_874_ = lean_ptr_addr(v_fst_860_);
v___x_875_ = lean_usize_dec_eq(v___x_873_, v___x_874_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_inc(v_declName_847_);
lean_dec_ref_known(v_e_710_, 4);
v___x_876_ = l_Lean_Expr_letE___override(v_declName_847_, v_fst_855_, v_fst_860_, v_fst_867_, v_nondep_851_);
v_r_720_ = v___x_876_;
v___y_721_ = v_snd_868_;
v___y_722_ = v_snd_866_;
goto v___jp_719_;
}
else
{
size_t v___x_877_; size_t v___x_878_; uint8_t v___x_879_; 
v___x_877_ = lean_ptr_addr(v_body_850_);
v___x_878_ = lean_ptr_addr(v_fst_867_);
v___x_879_ = lean_usize_dec_eq(v___x_877_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; 
lean_inc(v_declName_847_);
lean_dec_ref_known(v_e_710_, 4);
v___x_880_ = l_Lean_Expr_letE___override(v_declName_847_, v_fst_855_, v_fst_860_, v_fst_867_, v_nondep_851_);
v_r_720_ = v___x_880_;
v___y_721_ = v_snd_868_;
v___y_722_ = v_snd_866_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_867_);
lean_dec(v_fst_860_);
lean_dec(v_fst_855_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_868_;
v___y_722_ = v_snd_866_;
goto v___jp_719_;
}
}
}
}
case 10:
{
lean_object* v_data_881_; lean_object* v_expr_882_; lean_object* v___x_883_; lean_object* v_fst_884_; lean_object* v_snd_885_; lean_object* v_fst_886_; lean_object* v_snd_887_; size_t v___x_888_; size_t v___x_889_; uint8_t v___x_890_; 
v_data_881_ = lean_ctor_get(v_e_710_, 0);
v_expr_882_ = lean_ctor_get(v_e_710_, 1);
lean_inc_ref(v_expr_882_);
v___x_883_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_expr_882_, v_off_711_, v_a_712_, v_a_713_);
v_fst_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_fst_884_);
v_snd_885_ = lean_ctor_get(v___x_883_, 1);
lean_inc(v_snd_885_);
lean_dec_ref(v___x_883_);
v_fst_886_ = lean_ctor_get(v_fst_884_, 0);
lean_inc(v_fst_886_);
v_snd_887_ = lean_ctor_get(v_fst_884_, 1);
lean_inc(v_snd_887_);
lean_dec(v_fst_884_);
v___x_888_ = lean_ptr_addr(v_expr_882_);
v___x_889_ = lean_ptr_addr(v_fst_886_);
v___x_890_ = lean_usize_dec_eq(v___x_888_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; 
lean_inc(v_data_881_);
lean_dec_ref_known(v_e_710_, 2);
v___x_891_ = l_Lean_Expr_mdata___override(v_data_881_, v_fst_886_);
v_r_720_ = v___x_891_;
v___y_721_ = v_snd_887_;
v___y_722_ = v_snd_885_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_886_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_887_;
v___y_722_ = v_snd_885_;
goto v___jp_719_;
}
}
case 11:
{
lean_object* v_typeName_892_; lean_object* v_idx_893_; lean_object* v_struct_894_; lean_object* v___x_895_; lean_object* v_fst_896_; lean_object* v_snd_897_; lean_object* v_fst_898_; lean_object* v_snd_899_; size_t v___x_900_; size_t v___x_901_; uint8_t v___x_902_; 
v_typeName_892_ = lean_ctor_get(v_e_710_, 0);
v_idx_893_ = lean_ctor_get(v_e_710_, 1);
v_struct_894_ = lean_ctor_get(v_e_710_, 2);
lean_inc_ref(v_struct_894_);
v___x_895_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_708_, v_betaHead_709_, v_struct_894_, v_off_711_, v_a_712_, v_a_713_);
v_fst_896_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_fst_896_);
v_snd_897_ = lean_ctor_get(v___x_895_, 1);
lean_inc(v_snd_897_);
lean_dec_ref(v___x_895_);
v_fst_898_ = lean_ctor_get(v_fst_896_, 0);
lean_inc(v_fst_898_);
v_snd_899_ = lean_ctor_get(v_fst_896_, 1);
lean_inc(v_snd_899_);
lean_dec(v_fst_896_);
v___x_900_ = lean_ptr_addr(v_struct_894_);
v___x_901_ = lean_ptr_addr(v_fst_898_);
v___x_902_ = lean_usize_dec_eq(v___x_900_, v___x_901_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; 
lean_inc(v_idx_893_);
lean_inc(v_typeName_892_);
lean_dec_ref_known(v_e_710_, 3);
v___x_903_ = l_Lean_Expr_proj___override(v_typeName_892_, v_idx_893_, v_fst_898_);
v_r_720_ = v___x_903_;
v___y_721_ = v_snd_899_;
v___y_722_ = v_snd_897_;
goto v___jp_719_;
}
else
{
lean_dec(v_fst_898_);
v_r_720_ = v_e_710_;
v___y_721_ = v_snd_899_;
v___y_722_ = v_snd_897_;
goto v___jp_719_;
}
}
default: 
{
lean_dec(v_off_711_);
v_r_720_ = v_e_710_;
v___y_721_ = v_a_712_;
v___y_722_ = v_a_713_;
goto v___jp_719_;
}
}
}
v___jp_719_:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
lean_inc_ref(v_r_720_);
v___x_723_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(v___y_721_, v_key_718_, v_r_720_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v_r_720_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
lean_ctor_set(v___x_725_, 1, v___y_722_);
return v___x_725_;
}
}
else
{
lean_object* v___x_904_; lean_object* v___x_905_; 
lean_dec(v_off_711_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_e_710_);
lean_ctor_set(v___x_904_, 1, v_a_712_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v_a_713_);
return v___x_905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo(lean_object* v_b_906_, lean_object* v_subst_907_, uint8_t v_betaHead_908_, lean_object* v_a_909_){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v_fst_913_; lean_object* v_snd_914_; lean_object* v_fst_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
v___x_910_ = lean_unsigned_to_nat(0u);
v___x_911_ = lean_obj_once(&l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1, &l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1_once, _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1);
v___x_912_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_907_, v_betaHead_908_, v_b_906_, v___x_910_, v___x_911_, v_a_909_);
v_fst_913_ = lean_ctor_get(v___x_912_, 0);
lean_inc(v_fst_913_);
v_snd_914_ = lean_ctor_get(v___x_912_, 1);
lean_inc(v_snd_914_);
lean_dec_ref(v___x_912_);
v_fst_915_ = lean_ctor_get(v_fst_913_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v_fst_913_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; 
v_unused_923_ = lean_ctor_get(v_fst_913_, 1);
lean_dec(v_unused_923_);
v___x_917_ = v_fst_913_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_fst_915_);
lean_dec(v_fst_913_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 1, v_snd_914_);
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_fst_915_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_snd_914_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo___boxed(lean_object* v_b_924_, lean_object* v_subst_925_, lean_object* v_betaHead_926_, lean_object* v_a_927_){
_start:
{
uint8_t v_betaHead_boxed_928_; lean_object* v_res_929_; 
v_betaHead_boxed_928_ = lean_unbox(v_betaHead_926_);
v_res_929_ = l_Lean_Elab_RawTerm_instantiateRevMemo(v_b_924_, v_subst_925_, v_betaHead_boxed_928_, v_a_927_);
lean_dec_ref(v_subst_925_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2___boxed(lean_object* v_subst_930_, lean_object* v_betaHead_931_, lean_object* v_off_932_, lean_object* v_sz_933_, lean_object* v_i_934_, lean_object* v_bs_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
uint8_t v_betaHead_boxed_938_; size_t v_sz_boxed_939_; size_t v_i_boxed_940_; lean_object* v_res_941_; 
v_betaHead_boxed_938_ = lean_unbox(v_betaHead_931_);
v_sz_boxed_939_ = lean_unbox_usize(v_sz_933_);
lean_dec(v_sz_933_);
v_i_boxed_940_ = lean_unbox_usize(v_i_934_);
lean_dec(v_i_934_);
v_res_941_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(v_subst_930_, v_betaHead_boxed_938_, v_off_932_, v_sz_boxed_939_, v_i_boxed_940_, v_bs_935_, v___y_936_, v___y_937_);
lean_dec_ref(v_subst_930_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___boxed(lean_object* v_subst_942_, lean_object* v_betaHead_943_, lean_object* v_e_944_, lean_object* v_off_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
uint8_t v_betaHead_boxed_948_; lean_object* v_res_949_; 
v_betaHead_boxed_948_ = lean_unbox(v_betaHead_943_);
v_res_949_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_942_, v_betaHead_boxed_948_, v_e_944_, v_off_945_, v_a_946_, v_a_947_);
lean_dec_ref(v_subst_942_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0(lean_object* v_00_u03b2_950_, lean_object* v_m_951_, lean_object* v_a_952_, lean_object* v_b_953_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(v_m_951_, v_a_952_, v_b_953_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1(lean_object* v_00_u03b2_955_, lean_object* v_m_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_m_956_, v_a_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___boxed(lean_object* v_00_u03b2_959_, lean_object* v_m_960_, lean_object* v_a_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1(v_00_u03b2_959_, v_m_960_, v_a_961_);
lean_dec_ref(v_a_961_);
lean_dec_ref(v_m_960_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5(lean_object* v___x_963_, lean_object* v_inst_964_, lean_object* v_a_965_, lean_object* v___y_966_){
_start:
{
lean_object* v___x_967_; 
v___x_967_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(v___x_963_, v_a_965_, v___y_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___boxed(lean_object* v___x_968_, lean_object* v_inst_969_, lean_object* v_a_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5(v___x_968_, v_inst_969_, v_a_970_, v___y_971_);
lean_dec(v___x_968_);
return v_res_972_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1(lean_object* v_00_u03b2_973_, lean_object* v_a_974_, lean_object* v_x_975_){
_start:
{
uint8_t v___x_976_; 
v___x_976_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_974_, v_x_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___boxed(lean_object* v_00_u03b2_977_, lean_object* v_a_978_, lean_object* v_x_979_){
_start:
{
uint8_t v_res_980_; lean_object* v_r_981_; 
v_res_980_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1(v_00_u03b2_977_, v_a_978_, v_x_979_);
lean_dec(v_x_979_);
lean_dec_ref(v_a_978_);
v_r_981_ = lean_box(v_res_980_);
return v_r_981_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2(lean_object* v_00_u03b2_982_, lean_object* v_data_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(v_data_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3(lean_object* v_00_u03b2_985_, lean_object* v_a_986_, lean_object* v_b_987_, lean_object* v_x_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_986_, v_b_987_, v_x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5(lean_object* v_00_u03b2_990_, lean_object* v_a_991_, lean_object* v_x_992_){
_start:
{
lean_object* v___x_993_; 
v___x_993_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_991_, v_x_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___boxed(lean_object* v_00_u03b2_994_, lean_object* v_a_995_, lean_object* v_x_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5(v_00_u03b2_994_, v_a_995_, v_x_996_);
lean_dec(v_x_996_);
lean_dec_ref(v_a_995_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_998_, lean_object* v_i_999_, lean_object* v_source_1000_, lean_object* v_target_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(v_i_999_, v_source_1000_, v_target_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9(lean_object* v_00_u03b2_1003_, lean_object* v_x_1004_, lean_object* v_x_1005_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(v_x_1004_, v_x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(size_t v_a_1007_, lean_object* v_x_1008_){
_start:
{
if (!lean_is_scalar(v_x_1008_))
{
lean_object* v_key_1010_; lean_object* v_value_1011_; lean_object* v_tail_1012_; size_t v___x_1013_; uint8_t v___x_1014_; 
v_key_1010_ = lean_ctor_get(v_x_1008_, 0);
v_value_1011_ = lean_ctor_get(v_x_1008_, 1);
v_tail_1012_ = lean_ctor_get(v_x_1008_, 2);
v___x_1013_ = lean_unbox_usize(v_key_1010_);
v___x_1014_ = lean_usize_dec_eq(v___x_1013_, v_a_1007_);
if (v___x_1014_ == 0)
{
v_x_1008_ = v_tail_1012_;
goto _start;
}
else
{
lean_object* v___x_1016_; 
lean_inc(v_value_1011_);
v___x_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1016_, 0, v_value_1011_);
return v___x_1016_;
}
}
else
{
lean_object* v___x_1009_; 
v___x_1009_ = lean_box(0);
return v___x_1009_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg___boxed(lean_object* v_a_1017_, lean_object* v_x_1018_){
_start:
{
size_t v_a_boxed_1019_; lean_object* v_res_1020_; 
v_a_boxed_1019_ = lean_unbox_usize(v_a_1017_);
lean_dec(v_a_1017_);
v_res_1020_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_boxed_1019_, v_x_1018_);
lean_dec(v_x_1018_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(lean_object* v_m_1021_, size_t v_a_1022_){
_start:
{
lean_object* v_buckets_1023_; lean_object* v___x_1024_; uint64_t v___x_1025_; uint64_t v___x_1026_; uint64_t v___x_1027_; uint64_t v_fold_1028_; uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; size_t v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v_buckets_1023_ = lean_ctor_get(v_m_1021_, 1);
v___x_1024_ = lean_array_get_size(v_buckets_1023_);
v___x_1025_ = lean_usize_to_uint64(v_a_1022_);
v___x_1026_ = 32ULL;
v___x_1027_ = lean_uint64_shift_right(v___x_1025_, v___x_1026_);
v_fold_1028_ = lean_uint64_xor(v___x_1025_, v___x_1027_);
v___x_1029_ = 16ULL;
v___x_1030_ = lean_uint64_shift_right(v_fold_1028_, v___x_1029_);
v___x_1031_ = lean_uint64_xor(v_fold_1028_, v___x_1030_);
v___x_1032_ = lean_uint64_to_usize(v___x_1031_);
v___x_1033_ = lean_usize_of_nat(v___x_1024_);
v___x_1034_ = ((size_t)1ULL);
v___x_1035_ = lean_usize_sub(v___x_1033_, v___x_1034_);
v___x_1036_ = lean_usize_land(v___x_1032_, v___x_1035_);
v___x_1037_ = lean_array_uget_borrowed(v_buckets_1023_, v___x_1036_);
v___x_1038_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_1022_, v___x_1037_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg___boxed(lean_object* v_m_1039_, lean_object* v_a_1040_){
_start:
{
size_t v_a_boxed_1041_; lean_object* v_res_1042_; 
v_a_boxed_1041_ = lean_unbox_usize(v_a_1040_);
lean_dec(v_a_1040_);
v_res_1042_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_m_1039_, v_a_boxed_1041_);
lean_dec_ref(v_m_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(size_t v_a_1043_, lean_object* v_b_1044_, lean_object* v_x_1045_){
_start:
{
if (!lean_is_scalar(v_x_1045_))
{
lean_object* v_key_1046_; lean_object* v_value_1047_; lean_object* v_tail_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1062_; 
v_key_1046_ = lean_ctor_get(v_x_1045_, 0);
v_value_1047_ = lean_ctor_get(v_x_1045_, 1);
v_tail_1048_ = lean_ctor_get(v_x_1045_, 2);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_x_1045_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1050_ = v_x_1045_;
v_isShared_1051_ = v_isSharedCheck_1062_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_tail_1048_);
lean_inc(v_value_1047_);
lean_inc(v_key_1046_);
lean_dec(v_x_1045_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1062_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
size_t v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = lean_unbox_usize(v_key_1046_);
v___x_1053_ = lean_usize_dec_eq(v___x_1052_, v_a_1043_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1054_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1043_, v_b_1044_, v_tail_1048_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 2, v___x_1054_);
v___x_1056_ = v___x_1050_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_key_1046_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_value_1047_);
lean_ctor_set(v_reuseFailAlloc_1057_, 2, v___x_1054_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
else
{
lean_object* v___x_1058_; lean_object* v___x_1060_; 
lean_dec(v_value_1047_);
lean_dec(v_key_1046_);
v___x_1058_ = lean_box_usize(v_a_1043_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v_b_1044_);
lean_ctor_set(v___x_1050_, 0, v___x_1058_);
v___x_1060_ = v___x_1050_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1058_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_b_1044_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_tail_1048_);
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
else
{
lean_dec(v_b_1044_);
return v_x_1045_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg___boxed(lean_object* v_a_1063_, lean_object* v_b_1064_, lean_object* v_x_1065_){
_start:
{
size_t v_a_boxed_1066_; lean_object* v_res_1067_; 
v_a_boxed_1066_ = lean_unbox_usize(v_a_1063_);
lean_dec(v_a_1063_);
v_res_1067_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_boxed_1066_, v_b_1064_, v_x_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_1068_, lean_object* v_x_1069_){
_start:
{
if (!lean_is_scalar(v_x_1069_))
{
lean_object* v_key_1070_; lean_object* v_value_1071_; lean_object* v_tail_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1096_; 
v_key_1070_ = lean_ctor_get(v_x_1069_, 0);
v_value_1071_ = lean_ctor_get(v_x_1069_, 1);
v_tail_1072_ = lean_ctor_get(v_x_1069_, 2);
v_isSharedCheck_1096_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1074_ = v_x_1069_;
v_isShared_1075_ = v_isSharedCheck_1096_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_tail_1072_);
lean_inc(v_value_1071_);
lean_inc(v_key_1070_);
lean_dec(v_x_1069_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1096_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1076_; size_t v___x_1077_; uint64_t v___x_1078_; uint64_t v___x_1079_; uint64_t v___x_1080_; uint64_t v_fold_1081_; uint64_t v___x_1082_; uint64_t v___x_1083_; uint64_t v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; size_t v___x_1087_; size_t v___x_1088_; size_t v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1092_; 
v___x_1076_ = lean_array_get_size(v_x_1068_);
v___x_1077_ = lean_unbox_usize(v_key_1070_);
v___x_1078_ = lean_usize_to_uint64(v___x_1077_);
v___x_1079_ = 32ULL;
v___x_1080_ = lean_uint64_shift_right(v___x_1078_, v___x_1079_);
v_fold_1081_ = lean_uint64_xor(v___x_1078_, v___x_1080_);
v___x_1082_ = 16ULL;
v___x_1083_ = lean_uint64_shift_right(v_fold_1081_, v___x_1082_);
v___x_1084_ = lean_uint64_xor(v_fold_1081_, v___x_1083_);
v___x_1085_ = lean_uint64_to_usize(v___x_1084_);
v___x_1086_ = lean_usize_of_nat(v___x_1076_);
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_sub(v___x_1086_, v___x_1087_);
v___x_1089_ = lean_usize_land(v___x_1085_, v___x_1088_);
v___x_1090_ = lean_array_uget_borrowed(v_x_1068_, v___x_1089_);
lean_inc(v___x_1090_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 2, v___x_1090_);
v___x_1092_ = v___x_1074_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_key_1070_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v_value_1071_);
lean_ctor_set(v_reuseFailAlloc_1095_, 2, v___x_1090_);
v___x_1092_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
lean_object* v___x_1093_; 
v___x_1093_ = lean_array_uset(v_x_1068_, v___x_1089_, v___x_1092_);
v_x_1068_ = v___x_1093_;
v_x_1069_ = v_tail_1072_;
goto _start;
}
}
}
else
{
return v_x_1068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1097_, lean_object* v_source_1098_, lean_object* v_target_1099_){
_start:
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = lean_array_get_size(v_source_1098_);
v___x_1101_ = lean_nat_dec_lt(v_i_1097_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_dec_ref(v_source_1098_);
lean_dec(v_i_1097_);
return v_target_1099_;
}
else
{
lean_object* v_xs_1102_; lean_object* v_es_1103_; lean_object* v___x_1104_; lean_object* v_source_1105_; lean_object* v_target_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v_xs_1102_ = lean_ensure_exclusive_array(v_source_1098_);
v_es_1103_ = lean_array_fget_borrowed(v_xs_1102_, v_i_1097_);
v___x_1104_ = lean_box(0);
v_source_1105_ = lean_array_fset_exclusive_no_dec(v_xs_1102_, v_i_1097_, v___x_1104_);
v_target_1106_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1099_, v_es_1103_);
v___x_1107_ = lean_unsigned_to_nat(1u);
v___x_1108_ = lean_nat_add(v_i_1097_, v___x_1107_);
lean_dec(v_i_1097_);
v_i_1097_ = v___x_1108_;
v_source_1098_ = v_source_1105_;
v_target_1099_ = v_target_1106_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(lean_object* v_data_1110_){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v_nbuckets_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1111_ = lean_array_get_size(v_data_1110_);
v___x_1112_ = lean_unsigned_to_nat(2u);
v_nbuckets_1113_ = lean_nat_mul(v___x_1111_, v___x_1112_);
v___x_1114_ = lean_unsigned_to_nat(0u);
v___x_1115_ = lean_box(0);
v___x_1116_ = lean_mk_array(v_nbuckets_1113_, v___x_1115_);
v___x_1117_ = lean_array_propagate_mark(v_data_1110_, v___x_1116_);
v___x_1118_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(v___x_1114_, v_data_1110_, v___x_1117_);
return v___x_1118_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(size_t v_a_1119_, lean_object* v_x_1120_){
_start:
{
if (!lean_is_scalar(v_x_1120_))
{
lean_object* v_key_1122_; lean_object* v_tail_1123_; size_t v___x_1124_; uint8_t v___x_1125_; 
v_key_1122_ = lean_ctor_get(v_x_1120_, 0);
v_tail_1123_ = lean_ctor_get(v_x_1120_, 2);
v___x_1124_ = lean_unbox_usize(v_key_1122_);
v___x_1125_ = lean_usize_dec_eq(v___x_1124_, v_a_1119_);
if (v___x_1125_ == 0)
{
v_x_1120_ = v_tail_1123_;
goto _start;
}
else
{
return v___x_1125_;
}
}
else
{
uint8_t v___x_1121_; 
v___x_1121_ = 0;
return v___x_1121_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_1127_, lean_object* v_x_1128_){
_start:
{
size_t v_a_boxed_1129_; uint8_t v_res_1130_; lean_object* v_r_1131_; 
v_a_boxed_1129_ = lean_unbox_usize(v_a_1127_);
lean_dec(v_a_1127_);
v_res_1130_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_boxed_1129_, v_x_1128_);
lean_dec(v_x_1128_);
v_r_1131_ = lean_box(v_res_1130_);
return v_r_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(lean_object* v_m_1132_, size_t v_a_1133_, lean_object* v_b_1134_){
_start:
{
lean_object* v_size_1135_; lean_object* v_buckets_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1180_; 
v_size_1135_ = lean_ctor_get(v_m_1132_, 0);
v_buckets_1136_ = lean_ctor_get(v_m_1132_, 1);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_m_1132_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1138_ = v_m_1132_;
v_isShared_1139_ = v_isSharedCheck_1180_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_buckets_1136_);
lean_inc(v_size_1135_);
lean_dec(v_m_1132_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1180_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1140_; uint64_t v___x_1141_; uint64_t v___x_1142_; uint64_t v___x_1143_; uint64_t v_fold_1144_; uint64_t v___x_1145_; uint64_t v___x_1146_; uint64_t v___x_1147_; size_t v___x_1148_; size_t v___x_1149_; size_t v___x_1150_; size_t v___x_1151_; size_t v___x_1152_; lean_object* v_bkt_1153_; uint8_t v___x_1154_; 
v___x_1140_ = lean_array_get_size(v_buckets_1136_);
v___x_1141_ = lean_usize_to_uint64(v_a_1133_);
v___x_1142_ = 32ULL;
v___x_1143_ = lean_uint64_shift_right(v___x_1141_, v___x_1142_);
v_fold_1144_ = lean_uint64_xor(v___x_1141_, v___x_1143_);
v___x_1145_ = 16ULL;
v___x_1146_ = lean_uint64_shift_right(v_fold_1144_, v___x_1145_);
v___x_1147_ = lean_uint64_xor(v_fold_1144_, v___x_1146_);
v___x_1148_ = lean_uint64_to_usize(v___x_1147_);
v___x_1149_ = lean_usize_of_nat(v___x_1140_);
v___x_1150_ = ((size_t)1ULL);
v___x_1151_ = lean_usize_sub(v___x_1149_, v___x_1150_);
v___x_1152_ = lean_usize_land(v___x_1148_, v___x_1151_);
v_bkt_1153_ = lean_array_uget_borrowed(v_buckets_1136_, v___x_1152_);
v___x_1154_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_1133_, v_bkt_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; lean_object* v_size_x27_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v_buckets_x27_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1155_ = lean_unsigned_to_nat(1u);
v_size_x27_1156_ = lean_nat_add(v_size_1135_, v___x_1155_);
lean_dec(v_size_1135_);
v___x_1157_ = lean_box_usize(v_a_1133_);
lean_inc(v_bkt_1153_);
v___x_1158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
lean_ctor_set(v___x_1158_, 1, v_b_1134_);
lean_ctor_set(v___x_1158_, 2, v_bkt_1153_);
v_buckets_x27_1159_ = lean_array_uset(v_buckets_1136_, v___x_1152_, v___x_1158_);
v___x_1160_ = lean_unsigned_to_nat(4u);
v___x_1161_ = lean_nat_mul(v_size_x27_1156_, v___x_1160_);
v___x_1162_ = lean_unsigned_to_nat(3u);
v___x_1163_ = lean_nat_div(v___x_1161_, v___x_1162_);
lean_dec(v___x_1161_);
v___x_1164_ = lean_array_get_size(v_buckets_x27_1159_);
v___x_1165_ = lean_nat_dec_le(v___x_1163_, v___x_1164_);
lean_dec(v___x_1163_);
if (v___x_1165_ == 0)
{
lean_object* v_val_1166_; lean_object* v___x_1168_; 
v_val_1166_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(v_buckets_x27_1159_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 1, v_val_1166_);
lean_ctor_set(v___x_1138_, 0, v_size_x27_1156_);
v___x_1168_ = v___x_1138_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_size_x27_1156_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_val_1166_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
else
{
lean_object* v___x_1171_; 
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 1, v_buckets_x27_1159_);
lean_ctor_set(v___x_1138_, 0, v_size_x27_1156_);
v___x_1171_ = v___x_1138_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v_size_x27_1156_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_buckets_x27_1159_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
else
{
lean_object* v___x_1173_; lean_object* v_buckets_x27_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
lean_inc(v_bkt_1153_);
v___x_1173_ = lean_box(0);
v_buckets_x27_1174_ = lean_array_uset(v_buckets_1136_, v___x_1152_, v___x_1173_);
v___x_1175_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1133_, v_b_1134_, v_bkt_1153_);
v___x_1176_ = lean_array_uset(v_buckets_x27_1174_, v___x_1152_, v___x_1175_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 1, v___x_1176_);
v___x_1178_ = v___x_1138_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_size_1135_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg___boxed(lean_object* v_m_1181_, lean_object* v_a_1182_, lean_object* v_b_1183_){
_start:
{
size_t v_a_boxed_1184_; lean_object* v_res_1185_; 
v_a_boxed_1184_ = lean_unbox_usize(v_a_1182_);
lean_dec(v_a_1182_);
v_res_1185_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v_m_1181_, v_a_boxed_1184_, v_b_1183_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(lean_object* v_e_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v_r_1189_; lean_object* v___y_1190_; size_t v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = lean_ptr_addr(v_e_1186_);
v___x_1195_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_a_1187_, v___x_1194_);
if (lean_obj_tag(v___x_1195_) == 1)
{
lean_object* v_val_1196_; lean_object* v___x_1197_; 
lean_dec_ref(v_e_1186_);
v_val_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v_val_1196_);
lean_ctor_set(v___x_1197_, 1, v_a_1187_);
return v___x_1197_;
}
else
{
lean_dec(v___x_1195_);
switch(lean_ptr_tag(v_e_1186_))
{
case 10:
{
lean_object* v_expr_1198_; lean_object* v___x_1199_; lean_object* v_fst_1200_; lean_object* v_snd_1201_; 
v_expr_1198_ = lean_ctor_get(v_e_1186_, 1);
lean_inc_ref(v_expr_1198_);
v___x_1199_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_expr_1198_, v_a_1187_);
v_fst_1200_ = lean_ctor_get(v___x_1199_, 0);
lean_inc(v_fst_1200_);
v_snd_1201_ = lean_ctor_get(v___x_1199_, 1);
lean_inc(v_snd_1201_);
lean_dec_ref(v___x_1199_);
v_r_1189_ = v_fst_1200_;
v___y_1190_ = v_snd_1201_;
goto v___jp_1188_;
}
case 5:
{
lean_object* v_fn_1202_; lean_object* v_arg_1203_; lean_object* v___x_1204_; lean_object* v_fst_1205_; lean_object* v_snd_1206_; lean_object* v___x_1207_; lean_object* v_fst_1208_; lean_object* v_snd_1209_; size_t v___x_1210_; size_t v___x_1211_; uint8_t v___x_1212_; 
v_fn_1202_ = lean_ctor_get(v_e_1186_, 0);
v_arg_1203_ = lean_ctor_get(v_e_1186_, 1);
lean_inc_ref(v_fn_1202_);
v___x_1204_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_fn_1202_, v_a_1187_);
v_fst_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_fst_1205_);
v_snd_1206_ = lean_ctor_get(v___x_1204_, 1);
lean_inc(v_snd_1206_);
lean_dec_ref(v___x_1204_);
lean_inc_ref(v_arg_1203_);
v___x_1207_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_arg_1203_, v_snd_1206_);
v_fst_1208_ = lean_ctor_get(v___x_1207_, 0);
lean_inc(v_fst_1208_);
v_snd_1209_ = lean_ctor_get(v___x_1207_, 1);
lean_inc(v_snd_1209_);
lean_dec_ref(v___x_1207_);
v___x_1210_ = lean_ptr_addr(v_fn_1202_);
v___x_1211_ = lean_ptr_addr(v_fst_1205_);
v___x_1212_ = lean_usize_dec_eq(v___x_1210_, v___x_1211_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_Expr_app___override(v_fst_1205_, v_fst_1208_);
v_r_1189_ = v___x_1213_;
v___y_1190_ = v_snd_1209_;
goto v___jp_1188_;
}
else
{
size_t v___x_1214_; size_t v___x_1215_; uint8_t v___x_1216_; 
v___x_1214_ = lean_ptr_addr(v_arg_1203_);
v___x_1215_ = lean_ptr_addr(v_fst_1208_);
v___x_1216_ = lean_usize_dec_eq(v___x_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Lean_Expr_app___override(v_fst_1205_, v_fst_1208_);
v_r_1189_ = v___x_1217_;
v___y_1190_ = v_snd_1209_;
goto v___jp_1188_;
}
else
{
lean_dec(v_fst_1208_);
lean_dec(v_fst_1205_);
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_snd_1209_;
goto v___jp_1188_;
}
}
}
case 6:
{
lean_object* v_binderName_1218_; lean_object* v_binderType_1219_; lean_object* v_body_1220_; uint8_t v_binderInfo_1221_; lean_object* v___x_1222_; lean_object* v_fst_1223_; lean_object* v_snd_1224_; lean_object* v___x_1225_; lean_object* v_fst_1226_; lean_object* v_snd_1227_; size_t v___x_1228_; size_t v___x_1229_; uint8_t v___x_1230_; 
v_binderName_1218_ = lean_ctor_get(v_e_1186_, 0);
v_binderType_1219_ = lean_ctor_get(v_e_1186_, 1);
v_body_1220_ = lean_ctor_get(v_e_1186_, 2);
v_binderInfo_1221_ = lean_ctor_get_uint8(v_e_1186_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1219_);
v___x_1222_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_binderType_1219_, v_a_1187_);
v_fst_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_fst_1223_);
v_snd_1224_ = lean_ctor_get(v___x_1222_, 1);
lean_inc(v_snd_1224_);
lean_dec_ref(v___x_1222_);
lean_inc_ref(v_body_1220_);
v___x_1225_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1220_, v_snd_1224_);
v_fst_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_fst_1226_);
v_snd_1227_ = lean_ctor_get(v___x_1225_, 1);
lean_inc(v_snd_1227_);
lean_dec_ref(v___x_1225_);
v___x_1228_ = lean_ptr_addr(v_binderType_1219_);
v___x_1229_ = lean_ptr_addr(v_fst_1223_);
v___x_1230_ = lean_usize_dec_eq(v___x_1228_, v___x_1229_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1231_; 
lean_inc(v_binderName_1218_);
v___x_1231_ = l_Lean_Expr_lam___override(v_binderName_1218_, v_fst_1223_, v_fst_1226_, v_binderInfo_1221_);
v_r_1189_ = v___x_1231_;
v___y_1190_ = v_snd_1227_;
goto v___jp_1188_;
}
else
{
size_t v___x_1232_; size_t v___x_1233_; uint8_t v___x_1234_; 
v___x_1232_ = lean_ptr_addr(v_body_1220_);
v___x_1233_ = lean_ptr_addr(v_fst_1226_);
v___x_1234_ = lean_usize_dec_eq(v___x_1232_, v___x_1233_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; 
lean_inc(v_binderName_1218_);
v___x_1235_ = l_Lean_Expr_lam___override(v_binderName_1218_, v_fst_1223_, v_fst_1226_, v_binderInfo_1221_);
v_r_1189_ = v___x_1235_;
v___y_1190_ = v_snd_1227_;
goto v___jp_1188_;
}
else
{
uint8_t v___x_1236_; 
v___x_1236_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1221_, v_binderInfo_1221_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; 
lean_inc(v_binderName_1218_);
v___x_1237_ = l_Lean_Expr_lam___override(v_binderName_1218_, v_fst_1223_, v_fst_1226_, v_binderInfo_1221_);
v_r_1189_ = v___x_1237_;
v___y_1190_ = v_snd_1227_;
goto v___jp_1188_;
}
else
{
lean_dec(v_fst_1226_);
lean_dec(v_fst_1223_);
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_snd_1227_;
goto v___jp_1188_;
}
}
}
}
case 7:
{
lean_object* v_binderName_1238_; lean_object* v_binderType_1239_; lean_object* v_body_1240_; uint8_t v_binderInfo_1241_; lean_object* v___x_1242_; lean_object* v_fst_1243_; lean_object* v_snd_1244_; lean_object* v___x_1245_; lean_object* v_fst_1246_; lean_object* v_snd_1247_; size_t v___x_1248_; size_t v___x_1249_; uint8_t v___x_1250_; 
v_binderName_1238_ = lean_ctor_get(v_e_1186_, 0);
v_binderType_1239_ = lean_ctor_get(v_e_1186_, 1);
v_body_1240_ = lean_ctor_get(v_e_1186_, 2);
v_binderInfo_1241_ = lean_ctor_get_uint8(v_e_1186_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1239_);
v___x_1242_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_binderType_1239_, v_a_1187_);
v_fst_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_fst_1243_);
v_snd_1244_ = lean_ctor_get(v___x_1242_, 1);
lean_inc(v_snd_1244_);
lean_dec_ref(v___x_1242_);
lean_inc_ref(v_body_1240_);
v___x_1245_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1240_, v_snd_1244_);
v_fst_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_fst_1246_);
v_snd_1247_ = lean_ctor_get(v___x_1245_, 1);
lean_inc(v_snd_1247_);
lean_dec_ref(v___x_1245_);
v___x_1248_ = lean_ptr_addr(v_binderType_1239_);
v___x_1249_ = lean_ptr_addr(v_fst_1243_);
v___x_1250_ = lean_usize_dec_eq(v___x_1248_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; 
lean_inc(v_binderName_1238_);
v___x_1251_ = l_Lean_Expr_forallE___override(v_binderName_1238_, v_fst_1243_, v_fst_1246_, v_binderInfo_1241_);
v_r_1189_ = v___x_1251_;
v___y_1190_ = v_snd_1247_;
goto v___jp_1188_;
}
else
{
size_t v___x_1252_; size_t v___x_1253_; uint8_t v___x_1254_; 
v___x_1252_ = lean_ptr_addr(v_body_1240_);
v___x_1253_ = lean_ptr_addr(v_fst_1246_);
v___x_1254_ = lean_usize_dec_eq(v___x_1252_, v___x_1253_);
if (v___x_1254_ == 0)
{
lean_object* v___x_1255_; 
lean_inc(v_binderName_1238_);
v___x_1255_ = l_Lean_Expr_forallE___override(v_binderName_1238_, v_fst_1243_, v_fst_1246_, v_binderInfo_1241_);
v_r_1189_ = v___x_1255_;
v___y_1190_ = v_snd_1247_;
goto v___jp_1188_;
}
else
{
uint8_t v___x_1256_; 
v___x_1256_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1241_, v_binderInfo_1241_);
if (v___x_1256_ == 0)
{
lean_object* v___x_1257_; 
lean_inc(v_binderName_1238_);
v___x_1257_ = l_Lean_Expr_forallE___override(v_binderName_1238_, v_fst_1243_, v_fst_1246_, v_binderInfo_1241_);
v_r_1189_ = v___x_1257_;
v___y_1190_ = v_snd_1247_;
goto v___jp_1188_;
}
else
{
lean_dec(v_fst_1246_);
lean_dec(v_fst_1243_);
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_snd_1247_;
goto v___jp_1188_;
}
}
}
}
case 8:
{
lean_object* v_declName_1258_; lean_object* v_type_1259_; lean_object* v_value_1260_; lean_object* v_body_1261_; uint8_t v_nondep_1262_; lean_object* v___x_1263_; lean_object* v_fst_1264_; lean_object* v_snd_1265_; lean_object* v___x_1266_; lean_object* v_fst_1267_; lean_object* v_snd_1268_; lean_object* v___x_1269_; lean_object* v_fst_1270_; lean_object* v_snd_1271_; size_t v___x_1272_; size_t v___x_1273_; uint8_t v___x_1274_; 
v_declName_1258_ = lean_ctor_get(v_e_1186_, 0);
v_type_1259_ = lean_ctor_get(v_e_1186_, 1);
v_value_1260_ = lean_ctor_get(v_e_1186_, 2);
v_body_1261_ = lean_ctor_get(v_e_1186_, 3);
v_nondep_1262_ = lean_ctor_get_uint8(v_e_1186_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1259_);
v___x_1263_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_type_1259_, v_a_1187_);
v_fst_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_fst_1264_);
v_snd_1265_ = lean_ctor_get(v___x_1263_, 1);
lean_inc(v_snd_1265_);
lean_dec_ref(v___x_1263_);
lean_inc_ref(v_value_1260_);
v___x_1266_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_value_1260_, v_snd_1265_);
v_fst_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_fst_1267_);
v_snd_1268_ = lean_ctor_get(v___x_1266_, 1);
lean_inc(v_snd_1268_);
lean_dec_ref(v___x_1266_);
lean_inc_ref(v_body_1261_);
v___x_1269_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1261_, v_snd_1268_);
v_fst_1270_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_fst_1270_);
v_snd_1271_ = lean_ctor_get(v___x_1269_, 1);
lean_inc(v_snd_1271_);
lean_dec_ref(v___x_1269_);
v___x_1272_ = lean_ptr_addr(v_type_1259_);
v___x_1273_ = lean_ptr_addr(v_fst_1264_);
v___x_1274_ = lean_usize_dec_eq(v___x_1272_, v___x_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; 
lean_inc(v_declName_1258_);
v___x_1275_ = l_Lean_Expr_letE___override(v_declName_1258_, v_fst_1264_, v_fst_1267_, v_fst_1270_, v_nondep_1262_);
v_r_1189_ = v___x_1275_;
v___y_1190_ = v_snd_1271_;
goto v___jp_1188_;
}
else
{
size_t v___x_1276_; size_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1276_ = lean_ptr_addr(v_value_1260_);
v___x_1277_ = lean_ptr_addr(v_fst_1267_);
v___x_1278_ = lean_usize_dec_eq(v___x_1276_, v___x_1277_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; 
lean_inc(v_declName_1258_);
v___x_1279_ = l_Lean_Expr_letE___override(v_declName_1258_, v_fst_1264_, v_fst_1267_, v_fst_1270_, v_nondep_1262_);
v_r_1189_ = v___x_1279_;
v___y_1190_ = v_snd_1271_;
goto v___jp_1188_;
}
else
{
size_t v___x_1280_; size_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1280_ = lean_ptr_addr(v_body_1261_);
v___x_1281_ = lean_ptr_addr(v_fst_1270_);
v___x_1282_ = lean_usize_dec_eq(v___x_1280_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
lean_inc(v_declName_1258_);
v___x_1283_ = l_Lean_Expr_letE___override(v_declName_1258_, v_fst_1264_, v_fst_1267_, v_fst_1270_, v_nondep_1262_);
v_r_1189_ = v___x_1283_;
v___y_1190_ = v_snd_1271_;
goto v___jp_1188_;
}
else
{
lean_dec(v_fst_1270_);
lean_dec(v_fst_1267_);
lean_dec(v_fst_1264_);
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_snd_1271_;
goto v___jp_1188_;
}
}
}
}
case 11:
{
lean_object* v_typeName_1284_; lean_object* v_idx_1285_; lean_object* v_struct_1286_; lean_object* v___x_1287_; lean_object* v_fst_1288_; lean_object* v_snd_1289_; size_t v___x_1290_; size_t v___x_1291_; uint8_t v___x_1292_; 
v_typeName_1284_ = lean_ctor_get(v_e_1186_, 0);
v_idx_1285_ = lean_ctor_get(v_e_1186_, 1);
v_struct_1286_ = lean_ctor_get(v_e_1186_, 2);
lean_inc_ref(v_struct_1286_);
v___x_1287_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_struct_1286_, v_a_1187_);
v_fst_1288_ = lean_ctor_get(v___x_1287_, 0);
lean_inc(v_fst_1288_);
v_snd_1289_ = lean_ctor_get(v___x_1287_, 1);
lean_inc(v_snd_1289_);
lean_dec_ref(v___x_1287_);
v___x_1290_ = lean_ptr_addr(v_struct_1286_);
v___x_1291_ = lean_ptr_addr(v_fst_1288_);
v___x_1292_ = lean_usize_dec_eq(v___x_1290_, v___x_1291_);
if (v___x_1292_ == 0)
{
lean_object* v___x_1293_; 
lean_inc(v_idx_1285_);
lean_inc(v_typeName_1284_);
v___x_1293_ = l_Lean_Expr_proj___override(v_typeName_1284_, v_idx_1285_, v_fst_1288_);
v_r_1189_ = v___x_1293_;
v___y_1190_ = v_snd_1289_;
goto v___jp_1188_;
}
else
{
lean_dec(v_fst_1288_);
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_snd_1289_;
goto v___jp_1188_;
}
}
default: 
{
lean_inc_ref(v_e_1186_);
v_r_1189_ = v_e_1186_;
v___y_1190_ = v_a_1187_;
goto v___jp_1188_;
}
}
}
v___jp_1188_:
{
size_t v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1191_ = lean_ptr_addr(v_e_1186_);
lean_dec_ref(v_e_1186_);
lean_inc_ref(v_r_1189_);
v___x_1192_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v___y_1190_, v___x_1191_, v_r_1189_);
v___x_1193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1193_, 0, v_r_1189_);
lean_ctor_set(v___x_1193_, 1, v___x_1192_);
return v___x_1193_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0(lean_object* v_00_u03b2_1294_, lean_object* v_m_1295_, size_t v_a_1296_, lean_object* v_b_1297_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v_m_1295_, v_a_1296_, v_b_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___boxed(lean_object* v_00_u03b2_1299_, lean_object* v_m_1300_, lean_object* v_a_1301_, lean_object* v_b_1302_){
_start:
{
size_t v_a_boxed_1303_; lean_object* v_res_1304_; 
v_a_boxed_1303_ = lean_unbox_usize(v_a_1301_);
lean_dec(v_a_1301_);
v_res_1304_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0(v_00_u03b2_1299_, v_m_1300_, v_a_boxed_1303_, v_b_1302_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1(lean_object* v_00_u03b2_1305_, lean_object* v_m_1306_, size_t v_a_1307_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_m_1306_, v_a_1307_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___boxed(lean_object* v_00_u03b2_1309_, lean_object* v_m_1310_, lean_object* v_a_1311_){
_start:
{
size_t v_a_boxed_1312_; lean_object* v_res_1313_; 
v_a_boxed_1312_ = lean_unbox_usize(v_a_1311_);
lean_dec(v_a_1311_);
v_res_1313_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1(v_00_u03b2_1309_, v_m_1310_, v_a_boxed_1312_);
lean_dec_ref(v_m_1310_);
return v_res_1313_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0(lean_object* v_00_u03b2_1314_, size_t v_a_1315_, lean_object* v_x_1316_){
_start:
{
uint8_t v___x_1317_; 
v___x_1317_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_1315_, v_x_1316_);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1318_, lean_object* v_a_1319_, lean_object* v_x_1320_){
_start:
{
size_t v_a_boxed_1321_; uint8_t v_res_1322_; lean_object* v_r_1323_; 
v_a_boxed_1321_ = lean_unbox_usize(v_a_1319_);
lean_dec(v_a_1319_);
v_res_1322_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0(v_00_u03b2_1318_, v_a_boxed_1321_, v_x_1320_);
lean_dec(v_x_1320_);
v_r_1323_ = lean_box(v_res_1322_);
return v_r_1323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1(lean_object* v_00_u03b2_1324_, lean_object* v_data_1325_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(v_data_1325_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2(lean_object* v_00_u03b2_1327_, size_t v_a_1328_, lean_object* v_b_1329_, lean_object* v_x_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1328_, v_b_1329_, v_x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1332_, lean_object* v_a_1333_, lean_object* v_b_1334_, lean_object* v_x_1335_){
_start:
{
size_t v_a_boxed_1336_; lean_object* v_res_1337_; 
v_a_boxed_1336_ = lean_unbox_usize(v_a_1333_);
lean_dec(v_a_1333_);
v_res_1337_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2(v_00_u03b2_1332_, v_a_boxed_1336_, v_b_1334_, v_x_1335_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4(lean_object* v_00_u03b2_1338_, size_t v_a_1339_, lean_object* v_x_1340_){
_start:
{
lean_object* v___x_1341_; 
v___x_1341_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_1339_, v_x_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1342_, lean_object* v_a_1343_, lean_object* v_x_1344_){
_start:
{
size_t v_a_boxed_1345_; lean_object* v_res_1346_; 
v_a_boxed_1345_ = lean_unbox_usize(v_a_1343_);
lean_dec(v_a_1343_);
v_res_1346_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4(v_00_u03b2_1342_, v_a_boxed_1345_, v_x_1344_);
lean_dec(v_x_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1347_, lean_object* v_i_1348_, lean_object* v_source_1349_, lean_object* v_target_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(v_i_1348_, v_source_1349_, v_target_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1352_, lean_object* v_x_1353_, lean_object* v_x_1354_){
_start:
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1353_, v_x_1354_);
return v___x_1355_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_stripMData___closed__0(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = lean_box(0);
v___x_1357_ = lean_unsigned_to_nat(16u);
v___x_1358_ = lean_mk_array(v___x_1357_, v___x_1356_);
return v___x_1358_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_stripMData___closed__1(void){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1359_ = lean_obj_once(&l_Lean_Elab_RawTerm_stripMData___closed__0, &l_Lean_Elab_RawTerm_stripMData___closed__0_once, _init_l_Lean_Elab_RawTerm_stripMData___closed__0);
v___x_1360_ = lean_unsigned_to_nat(0u);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v___x_1359_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_stripMData(lean_object* v_e_1362_){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v_fst_1365_; 
v___x_1363_ = lean_obj_once(&l_Lean_Elab_RawTerm_stripMData___closed__1, &l_Lean_Elab_RawTerm_stripMData___closed__1_once, _init_l_Lean_Elab_RawTerm_stripMData___closed__1);
v___x_1364_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_e_1362_, v___x_1363_);
v_fst_1365_ = lean_ctor_get(v___x_1364_, 0);
lean_inc(v_fst_1365_);
lean_dec_ref(v___x_1364_);
return v_fst_1365_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_RawTerm_Subst(builtin);
}
#ifdef __cplusplus
}
#endif
