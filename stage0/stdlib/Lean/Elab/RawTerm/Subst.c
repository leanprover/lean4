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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_betaMemo(lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_38_) == 0)
{
lean_object* v___x_39_; 
v___x_39_ = lean_box(0);
return v___x_39_;
}
else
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
if (lean_obj_tag(v_x_72_) == 0)
{
lean_dec(v_b_71_);
lean_dec_ref(v_a_70_);
return v_x_72_;
}
else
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
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(lean_object* v_a_88_, lean_object* v_x_89_){
_start:
{
if (lean_obj_tag(v_x_89_) == 0)
{
uint8_t v___x_90_; 
v___x_90_ = 0;
return v___x_90_;
}
else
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
if (lean_obj_tag(v_x_100_) == 0)
{
return v_x_99_;
}
else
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
lean_object* v_es_132_; lean_object* v___x_133_; lean_object* v_source_134_; lean_object* v_target_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v_es_132_ = lean_array_fget(v_source_128_, v_i_127_);
v___x_133_ = lean_box(0);
v_source_134_ = lean_array_fset(v_source_128_, v_i_127_, v___x_133_);
v_target_135_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_129_, v_es_132_);
v___x_136_ = lean_unsigned_to_nat(1u);
v___x_137_ = lean_nat_add(v_i_127_, v___x_136_);
lean_dec(v_i_127_);
v_i_127_ = v___x_137_;
v_source_128_ = v_source_134_;
v_target_129_ = v_target_135_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(lean_object* v_data_139_){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v_nbuckets_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_140_ = lean_array_get_size(v_data_139_);
v___x_141_ = lean_unsigned_to_nat(2u);
v_nbuckets_142_ = lean_nat_mul(v___x_140_, v___x_141_);
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = lean_box(0);
v___x_145_ = lean_mk_array(v_nbuckets_142_, v___x_144_);
v___x_146_ = lean_array_propagate_mark(v_data_139_, v___x_145_);
v___x_147_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(v___x_143_, v_data_139_, v___x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(lean_object* v_m_148_, lean_object* v_a_149_, lean_object* v_b_150_){
_start:
{
lean_object* v_size_151_; lean_object* v_buckets_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_195_; 
v_size_151_ = lean_ctor_get(v_m_148_, 0);
v_buckets_152_ = lean_ctor_get(v_m_148_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_m_148_);
if (v_isSharedCheck_195_ == 0)
{
v___x_154_ = v_m_148_;
v_isShared_155_ = v_isSharedCheck_195_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_buckets_152_);
lean_inc(v_size_151_);
lean_dec(v_m_148_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_195_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v___x_156_; uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v___x_159_; uint64_t v_fold_160_; uint64_t v___x_161_; uint64_t v___x_162_; uint64_t v___x_163_; size_t v___x_164_; size_t v___x_165_; size_t v___x_166_; size_t v___x_167_; size_t v___x_168_; lean_object* v_bkt_169_; uint8_t v___x_170_; 
v___x_156_ = lean_array_get_size(v_buckets_152_);
v___x_157_ = l_Lean_Elab_RawTerm_instHashableLiftKey_hash(v_a_149_);
v___x_158_ = 32ULL;
v___x_159_ = lean_uint64_shift_right(v___x_157_, v___x_158_);
v_fold_160_ = lean_uint64_xor(v___x_157_, v___x_159_);
v___x_161_ = 16ULL;
v___x_162_ = lean_uint64_shift_right(v_fold_160_, v___x_161_);
v___x_163_ = lean_uint64_xor(v_fold_160_, v___x_162_);
v___x_164_ = lean_uint64_to_usize(v___x_163_);
v___x_165_ = lean_usize_of_nat(v___x_156_);
v___x_166_ = ((size_t)1ULL);
v___x_167_ = lean_usize_sub(v___x_165_, v___x_166_);
v___x_168_ = lean_usize_land(v___x_164_, v___x_167_);
v_bkt_169_ = lean_array_uget_borrowed(v_buckets_152_, v___x_168_);
v___x_170_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(v_a_149_, v_bkt_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; lean_object* v_size_x27_172_; lean_object* v___x_173_; lean_object* v_buckets_x27_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_171_ = lean_unsigned_to_nat(1u);
v_size_x27_172_ = lean_nat_add(v_size_151_, v___x_171_);
lean_dec(v_size_151_);
lean_inc(v_bkt_169_);
v___x_173_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_173_, 0, v_a_149_);
lean_ctor_set(v___x_173_, 1, v_b_150_);
lean_ctor_set(v___x_173_, 2, v_bkt_169_);
v_buckets_x27_174_ = lean_array_uset(v_buckets_152_, v___x_168_, v___x_173_);
v___x_175_ = lean_unsigned_to_nat(4u);
v___x_176_ = lean_nat_mul(v_size_x27_172_, v___x_175_);
v___x_177_ = lean_unsigned_to_nat(3u);
v___x_178_ = lean_nat_div(v___x_176_, v___x_177_);
lean_dec(v___x_176_);
v___x_179_ = lean_array_get_size(v_buckets_x27_174_);
v___x_180_ = lean_nat_dec_le(v___x_178_, v___x_179_);
lean_dec(v___x_178_);
if (v___x_180_ == 0)
{
lean_object* v_val_181_; lean_object* v___x_183_; 
v_val_181_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(v_buckets_x27_174_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v_val_181_);
lean_ctor_set(v___x_154_, 0, v_size_x27_172_);
v___x_183_ = v___x_154_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v_size_x27_172_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v_val_181_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
else
{
lean_object* v___x_186_; 
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v_buckets_x27_174_);
lean_ctor_set(v___x_154_, 0, v_size_x27_172_);
v___x_186_ = v___x_154_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v_size_x27_172_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_buckets_x27_174_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
else
{
lean_object* v___x_188_; lean_object* v_buckets_x27_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
lean_inc(v_bkt_169_);
v___x_188_ = lean_box(0);
v_buckets_x27_189_ = lean_array_uset(v_buckets_152_, v___x_168_, v___x_188_);
v___x_190_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(v_a_149_, v_b_150_, v_bkt_169_);
v___x_191_ = lean_array_uset(v_buckets_x27_189_, v___x_168_, v___x_190_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_191_);
v___x_193_ = v___x_154_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_size_151_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_191_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(lean_object* v_d_196_, lean_object* v_e_197_, lean_object* v_s_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = l_Lean_Expr_looseBVarRange(v_e_197_);
v___x_201_ = lean_nat_dec_le(v___x_200_, v_s_198_);
lean_dec(v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v_map_202_; lean_object* v_keep_203_; size_t v___x_204_; lean_object* v_key_205_; lean_object* v_r_207_; lean_object* v_map_208_; lean_object* v_keep_209_; lean_object* v_r_215_; lean_object* v___y_216_; lean_object* v___x_219_; 
v_map_202_ = lean_ctor_get(v_a_199_, 0);
v_keep_203_ = lean_ctor_get(v_a_199_, 1);
v___x_204_ = lean_ptr_addr(v_e_197_);
lean_inc(v_d_196_);
lean_inc(v_s_198_);
v_key_205_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1);
lean_ctor_set(v_key_205_, 0, v_s_198_);
lean_ctor_set(v_key_205_, 1, v_d_196_);
lean_ctor_set_usize(v_key_205_, 2, v___x_204_);
v___x_219_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(v_map_202_, v_key_205_);
if (lean_obj_tag(v___x_219_) == 1)
{
lean_object* v_val_220_; lean_object* v___x_221_; 
lean_dec_ref_known(v_key_205_, 2);
lean_dec(v_s_198_);
lean_dec_ref(v_e_197_);
lean_dec(v_d_196_);
v_val_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_val_220_);
lean_dec_ref_known(v___x_219_, 1);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v_val_220_);
lean_ctor_set(v___x_221_, 1, v_a_199_);
return v___x_221_;
}
else
{
lean_dec(v___x_219_);
switch(lean_obj_tag(v_e_197_))
{
case 0:
{
lean_object* v_deBruijnIndex_222_; lean_object* v___x_223_; lean_object* v___x_224_; 
lean_inc_ref(v_keep_203_);
lean_inc_ref(v_map_202_);
lean_dec_ref(v_a_199_);
lean_dec(v_s_198_);
v_deBruijnIndex_222_ = lean_ctor_get(v_e_197_, 0);
v___x_223_ = lean_nat_add(v_deBruijnIndex_222_, v_d_196_);
lean_dec(v_d_196_);
v___x_224_ = l_Lean_mkBVar(v___x_223_);
v_r_207_ = v___x_224_;
v_map_208_ = v_map_202_;
v_keep_209_ = v_keep_203_;
goto v___jp_206_;
}
case 5:
{
lean_object* v_fn_225_; lean_object* v_arg_226_; lean_object* v___x_227_; lean_object* v_fst_228_; lean_object* v_snd_229_; lean_object* v___x_230_; lean_object* v_fst_231_; lean_object* v_snd_232_; size_t v___x_233_; size_t v___x_234_; uint8_t v___x_235_; 
v_fn_225_ = lean_ctor_get(v_e_197_, 0);
v_arg_226_ = lean_ctor_get(v_e_197_, 1);
lean_inc(v_s_198_);
lean_inc_ref(v_fn_225_);
lean_inc(v_d_196_);
v___x_227_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_fn_225_, v_s_198_, v_a_199_);
v_fst_228_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_fst_228_);
v_snd_229_ = lean_ctor_get(v___x_227_, 1);
lean_inc(v_snd_229_);
lean_dec_ref(v___x_227_);
lean_inc_ref(v_arg_226_);
v___x_230_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_arg_226_, v_s_198_, v_snd_229_);
v_fst_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_fst_231_);
v_snd_232_ = lean_ctor_get(v___x_230_, 1);
lean_inc(v_snd_232_);
lean_dec_ref(v___x_230_);
v___x_233_ = lean_ptr_addr(v_fn_225_);
v___x_234_ = lean_ptr_addr(v_fst_228_);
v___x_235_ = lean_usize_dec_eq(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_Expr_app___override(v_fst_228_, v_fst_231_);
v_r_215_ = v___x_236_;
v___y_216_ = v_snd_232_;
goto v___jp_214_;
}
else
{
size_t v___x_237_; size_t v___x_238_; uint8_t v___x_239_; 
v___x_237_ = lean_ptr_addr(v_arg_226_);
v___x_238_ = lean_ptr_addr(v_fst_231_);
v___x_239_ = lean_usize_dec_eq(v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; 
v___x_240_ = l_Lean_Expr_app___override(v_fst_228_, v_fst_231_);
v_r_215_ = v___x_240_;
v___y_216_ = v_snd_232_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_231_);
lean_dec(v_fst_228_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_232_;
goto v___jp_214_;
}
}
}
case 6:
{
lean_object* v_binderName_241_; lean_object* v_binderType_242_; lean_object* v_body_243_; uint8_t v_binderInfo_244_; lean_object* v___x_245_; lean_object* v_fst_246_; lean_object* v_snd_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v_fst_251_; lean_object* v_snd_252_; size_t v___x_253_; size_t v___x_254_; uint8_t v___x_255_; 
v_binderName_241_ = lean_ctor_get(v_e_197_, 0);
v_binderType_242_ = lean_ctor_get(v_e_197_, 1);
v_body_243_ = lean_ctor_get(v_e_197_, 2);
v_binderInfo_244_ = lean_ctor_get_uint8(v_e_197_, sizeof(void*)*3 + 8);
lean_inc(v_s_198_);
lean_inc_ref(v_binderType_242_);
lean_inc(v_d_196_);
v___x_245_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_binderType_242_, v_s_198_, v_a_199_);
v_fst_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_fst_246_);
v_snd_247_ = lean_ctor_get(v___x_245_, 1);
lean_inc(v_snd_247_);
lean_dec_ref(v___x_245_);
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_nat_add(v_s_198_, v___x_248_);
lean_dec(v_s_198_);
lean_inc_ref(v_body_243_);
v___x_250_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_body_243_, v___x_249_, v_snd_247_);
v_fst_251_ = lean_ctor_get(v___x_250_, 0);
lean_inc(v_fst_251_);
v_snd_252_ = lean_ctor_get(v___x_250_, 1);
lean_inc(v_snd_252_);
lean_dec_ref(v___x_250_);
v___x_253_ = lean_ptr_addr(v_binderType_242_);
v___x_254_ = lean_ptr_addr(v_fst_246_);
v___x_255_ = lean_usize_dec_eq(v___x_253_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; 
lean_inc(v_binderName_241_);
v___x_256_ = l_Lean_Expr_lam___override(v_binderName_241_, v_fst_246_, v_fst_251_, v_binderInfo_244_);
v_r_215_ = v___x_256_;
v___y_216_ = v_snd_252_;
goto v___jp_214_;
}
else
{
size_t v___x_257_; size_t v___x_258_; uint8_t v___x_259_; 
v___x_257_ = lean_ptr_addr(v_body_243_);
v___x_258_ = lean_ptr_addr(v_fst_251_);
v___x_259_ = lean_usize_dec_eq(v___x_257_, v___x_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
lean_inc(v_binderName_241_);
v___x_260_ = l_Lean_Expr_lam___override(v_binderName_241_, v_fst_246_, v_fst_251_, v_binderInfo_244_);
v_r_215_ = v___x_260_;
v___y_216_ = v_snd_252_;
goto v___jp_214_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_244_, v_binderInfo_244_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
lean_inc(v_binderName_241_);
v___x_262_ = l_Lean_Expr_lam___override(v_binderName_241_, v_fst_246_, v_fst_251_, v_binderInfo_244_);
v_r_215_ = v___x_262_;
v___y_216_ = v_snd_252_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_251_);
lean_dec(v_fst_246_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_252_;
goto v___jp_214_;
}
}
}
}
case 7:
{
lean_object* v_binderName_263_; lean_object* v_binderType_264_; lean_object* v_body_265_; uint8_t v_binderInfo_266_; lean_object* v___x_267_; lean_object* v_fst_268_; lean_object* v_snd_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v_fst_273_; lean_object* v_snd_274_; size_t v___x_275_; size_t v___x_276_; uint8_t v___x_277_; 
v_binderName_263_ = lean_ctor_get(v_e_197_, 0);
v_binderType_264_ = lean_ctor_get(v_e_197_, 1);
v_body_265_ = lean_ctor_get(v_e_197_, 2);
v_binderInfo_266_ = lean_ctor_get_uint8(v_e_197_, sizeof(void*)*3 + 8);
lean_inc(v_s_198_);
lean_inc_ref(v_binderType_264_);
lean_inc(v_d_196_);
v___x_267_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_binderType_264_, v_s_198_, v_a_199_);
v_fst_268_ = lean_ctor_get(v___x_267_, 0);
lean_inc(v_fst_268_);
v_snd_269_ = lean_ctor_get(v___x_267_, 1);
lean_inc(v_snd_269_);
lean_dec_ref(v___x_267_);
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = lean_nat_add(v_s_198_, v___x_270_);
lean_dec(v_s_198_);
lean_inc_ref(v_body_265_);
v___x_272_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_body_265_, v___x_271_, v_snd_269_);
v_fst_273_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_fst_273_);
v_snd_274_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_snd_274_);
lean_dec_ref(v___x_272_);
v___x_275_ = lean_ptr_addr(v_binderType_264_);
v___x_276_ = lean_ptr_addr(v_fst_268_);
v___x_277_ = lean_usize_dec_eq(v___x_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; 
lean_inc(v_binderName_263_);
v___x_278_ = l_Lean_Expr_forallE___override(v_binderName_263_, v_fst_268_, v_fst_273_, v_binderInfo_266_);
v_r_215_ = v___x_278_;
v___y_216_ = v_snd_274_;
goto v___jp_214_;
}
else
{
size_t v___x_279_; size_t v___x_280_; uint8_t v___x_281_; 
v___x_279_ = lean_ptr_addr(v_body_265_);
v___x_280_ = lean_ptr_addr(v_fst_273_);
v___x_281_ = lean_usize_dec_eq(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; 
lean_inc(v_binderName_263_);
v___x_282_ = l_Lean_Expr_forallE___override(v_binderName_263_, v_fst_268_, v_fst_273_, v_binderInfo_266_);
v_r_215_ = v___x_282_;
v___y_216_ = v_snd_274_;
goto v___jp_214_;
}
else
{
uint8_t v___x_283_; 
v___x_283_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_266_, v_binderInfo_266_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; 
lean_inc(v_binderName_263_);
v___x_284_ = l_Lean_Expr_forallE___override(v_binderName_263_, v_fst_268_, v_fst_273_, v_binderInfo_266_);
v_r_215_ = v___x_284_;
v___y_216_ = v_snd_274_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_273_);
lean_dec(v_fst_268_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_274_;
goto v___jp_214_;
}
}
}
}
case 8:
{
lean_object* v_declName_285_; lean_object* v_type_286_; lean_object* v_value_287_; lean_object* v_body_288_; uint8_t v_nondep_289_; lean_object* v___x_290_; lean_object* v_fst_291_; lean_object* v_snd_292_; lean_object* v___x_293_; lean_object* v_fst_294_; lean_object* v_snd_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v_fst_299_; lean_object* v_snd_300_; size_t v___x_301_; size_t v___x_302_; uint8_t v___x_303_; 
v_declName_285_ = lean_ctor_get(v_e_197_, 0);
v_type_286_ = lean_ctor_get(v_e_197_, 1);
v_value_287_ = lean_ctor_get(v_e_197_, 2);
v_body_288_ = lean_ctor_get(v_e_197_, 3);
v_nondep_289_ = lean_ctor_get_uint8(v_e_197_, sizeof(void*)*4 + 8);
lean_inc_n(v_s_198_, 2);
lean_inc_ref(v_type_286_);
lean_inc_n(v_d_196_, 2);
v___x_290_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_type_286_, v_s_198_, v_a_199_);
v_fst_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_fst_291_);
v_snd_292_ = lean_ctor_get(v___x_290_, 1);
lean_inc(v_snd_292_);
lean_dec_ref(v___x_290_);
lean_inc_ref(v_value_287_);
v___x_293_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_value_287_, v_s_198_, v_snd_292_);
v_fst_294_ = lean_ctor_get(v___x_293_, 0);
lean_inc(v_fst_294_);
v_snd_295_ = lean_ctor_get(v___x_293_, 1);
lean_inc(v_snd_295_);
lean_dec_ref(v___x_293_);
v___x_296_ = lean_unsigned_to_nat(1u);
v___x_297_ = lean_nat_add(v_s_198_, v___x_296_);
lean_dec(v_s_198_);
lean_inc_ref(v_body_288_);
v___x_298_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_body_288_, v___x_297_, v_snd_295_);
v_fst_299_ = lean_ctor_get(v___x_298_, 0);
lean_inc(v_fst_299_);
v_snd_300_ = lean_ctor_get(v___x_298_, 1);
lean_inc(v_snd_300_);
lean_dec_ref(v___x_298_);
v___x_301_ = lean_ptr_addr(v_type_286_);
v___x_302_ = lean_ptr_addr(v_fst_291_);
v___x_303_ = lean_usize_dec_eq(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; 
lean_inc(v_declName_285_);
v___x_304_ = l_Lean_Expr_letE___override(v_declName_285_, v_fst_291_, v_fst_294_, v_fst_299_, v_nondep_289_);
v_r_215_ = v___x_304_;
v___y_216_ = v_snd_300_;
goto v___jp_214_;
}
else
{
size_t v___x_305_; size_t v___x_306_; uint8_t v___x_307_; 
v___x_305_ = lean_ptr_addr(v_value_287_);
v___x_306_ = lean_ptr_addr(v_fst_294_);
v___x_307_ = lean_usize_dec_eq(v___x_305_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; 
lean_inc(v_declName_285_);
v___x_308_ = l_Lean_Expr_letE___override(v_declName_285_, v_fst_291_, v_fst_294_, v_fst_299_, v_nondep_289_);
v_r_215_ = v___x_308_;
v___y_216_ = v_snd_300_;
goto v___jp_214_;
}
else
{
size_t v___x_309_; size_t v___x_310_; uint8_t v___x_311_; 
v___x_309_ = lean_ptr_addr(v_body_288_);
v___x_310_ = lean_ptr_addr(v_fst_299_);
v___x_311_ = lean_usize_dec_eq(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; 
lean_inc(v_declName_285_);
v___x_312_ = l_Lean_Expr_letE___override(v_declName_285_, v_fst_291_, v_fst_294_, v_fst_299_, v_nondep_289_);
v_r_215_ = v___x_312_;
v___y_216_ = v_snd_300_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_299_);
lean_dec(v_fst_294_);
lean_dec(v_fst_291_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_300_;
goto v___jp_214_;
}
}
}
}
case 10:
{
lean_object* v_data_313_; lean_object* v_expr_314_; lean_object* v___x_315_; lean_object* v_fst_316_; lean_object* v_snd_317_; size_t v___x_318_; size_t v___x_319_; uint8_t v___x_320_; 
v_data_313_ = lean_ctor_get(v_e_197_, 0);
v_expr_314_ = lean_ctor_get(v_e_197_, 1);
lean_inc_ref(v_expr_314_);
v___x_315_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_expr_314_, v_s_198_, v_a_199_);
v_fst_316_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_fst_316_);
v_snd_317_ = lean_ctor_get(v___x_315_, 1);
lean_inc(v_snd_317_);
lean_dec_ref(v___x_315_);
v___x_318_ = lean_ptr_addr(v_expr_314_);
v___x_319_ = lean_ptr_addr(v_fst_316_);
v___x_320_ = lean_usize_dec_eq(v___x_318_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; 
lean_inc(v_data_313_);
v___x_321_ = l_Lean_Expr_mdata___override(v_data_313_, v_fst_316_);
v_r_215_ = v___x_321_;
v___y_216_ = v_snd_317_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_316_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_317_;
goto v___jp_214_;
}
}
case 11:
{
lean_object* v_typeName_322_; lean_object* v_idx_323_; lean_object* v_struct_324_; lean_object* v___x_325_; lean_object* v_fst_326_; lean_object* v_snd_327_; size_t v___x_328_; size_t v___x_329_; uint8_t v___x_330_; 
v_typeName_322_ = lean_ctor_get(v_e_197_, 0);
v_idx_323_ = lean_ctor_get(v_e_197_, 1);
v_struct_324_ = lean_ctor_get(v_e_197_, 2);
lean_inc_ref(v_struct_324_);
v___x_325_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_196_, v_struct_324_, v_s_198_, v_a_199_);
v_fst_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_fst_326_);
v_snd_327_ = lean_ctor_get(v___x_325_, 1);
lean_inc(v_snd_327_);
lean_dec_ref(v___x_325_);
v___x_328_ = lean_ptr_addr(v_struct_324_);
v___x_329_ = lean_ptr_addr(v_fst_326_);
v___x_330_ = lean_usize_dec_eq(v___x_328_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; 
lean_inc(v_idx_323_);
lean_inc(v_typeName_322_);
v___x_331_ = l_Lean_Expr_proj___override(v_typeName_322_, v_idx_323_, v_fst_326_);
v_r_215_ = v___x_331_;
v___y_216_ = v_snd_327_;
goto v___jp_214_;
}
else
{
lean_dec(v_fst_326_);
lean_inc_ref(v_e_197_);
v_r_215_ = v_e_197_;
v___y_216_ = v_snd_327_;
goto v___jp_214_;
}
}
default: 
{
lean_inc_ref(v_keep_203_);
lean_inc_ref(v_map_202_);
lean_dec_ref(v_a_199_);
lean_dec(v_s_198_);
lean_dec(v_d_196_);
lean_inc_ref(v_e_197_);
v_r_207_ = v_e_197_;
v_map_208_ = v_map_202_;
v_keep_209_ = v_keep_203_;
goto v___jp_206_;
}
}
}
v___jp_206_:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
lean_inc_ref(v_r_207_);
v___x_210_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(v_map_208_, v_key_205_, v_r_207_);
v___x_211_ = lean_array_push(v_keep_209_, v_e_197_);
v___x_212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_212_, 0, v___x_210_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
v___x_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_213_, 0, v_r_207_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
return v___x_213_;
}
v___jp_214_:
{
lean_object* v_map_217_; lean_object* v_keep_218_; 
v_map_217_ = lean_ctor_get(v___y_216_, 0);
lean_inc_ref(v_map_217_);
v_keep_218_ = lean_ctor_get(v___y_216_, 1);
lean_inc_ref(v_keep_218_);
lean_dec_ref(v___y_216_);
v_r_207_ = v_r_215_;
v_map_208_ = v_map_217_;
v_keep_209_ = v_keep_218_;
goto v___jp_206_;
}
}
else
{
lean_object* v___x_332_; 
lean_dec(v_s_198_);
lean_dec(v_d_196_);
v___x_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_332_, 0, v_e_197_);
lean_ctor_set(v___x_332_, 1, v_a_199_);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0(lean_object* v_00_u03b2_333_, lean_object* v_m_334_, lean_object* v_a_335_, lean_object* v_b_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0___redArg(v_m_334_, v_a_335_, v_b_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1(lean_object* v_00_u03b2_338_, lean_object* v_m_339_, lean_object* v_a_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___redArg(v_m_339_, v_a_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1___boxed(lean_object* v_00_u03b2_342_, lean_object* v_m_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1(v_00_u03b2_342_, v_m_343_, v_a_344_);
lean_dec_ref(v_a_344_);
lean_dec_ref(v_m_343_);
return v_res_345_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0(lean_object* v_00_u03b2_346_, lean_object* v_a_347_, lean_object* v_x_348_){
_start:
{
uint8_t v___x_349_; 
v___x_349_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___redArg(v_a_347_, v_x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_350_, lean_object* v_a_351_, lean_object* v_x_352_){
_start:
{
uint8_t v_res_353_; lean_object* v_r_354_; 
v_res_353_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__0(v_00_u03b2_350_, v_a_351_, v_x_352_);
lean_dec(v_x_352_);
lean_dec_ref(v_a_351_);
v_r_354_ = lean_box(v_res_353_);
return v_r_354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1(lean_object* v_00_u03b2_355_, lean_object* v_data_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1___redArg(v_data_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2(lean_object* v_00_u03b2_358_, lean_object* v_a_359_, lean_object* v_b_360_, lean_object* v_x_361_){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__2___redArg(v_a_359_, v_b_360_, v_x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4(lean_object* v_00_u03b2_363_, lean_object* v_a_364_, lean_object* v_x_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___redArg(v_a_364_, v_x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_367_, lean_object* v_a_368_, lean_object* v_x_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__1_spec__4(v_00_u03b2_367_, v_a_368_, v_x_369_);
lean_dec(v_x_369_);
lean_dec_ref(v_a_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_371_, lean_object* v_i_372_, lean_object* v_source_373_, lean_object* v_target_374_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2___redArg(v_i_372_, v_source_373_, v_target_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_376_, lean_object* v_x_377_, lean_object* v_x_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_377_, v_x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_liftMemo(lean_object* v_e_380_, lean_object* v_d_381_, lean_object* v_s_382_, lean_object* v_a_383_){
_start:
{
lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = lean_nat_dec_eq(v_d_381_, v___x_384_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
v___x_386_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_liftMemo_go(v_d_381_, v_e_380_, v_s_382_, v_a_383_);
return v___x_386_;
}
else
{
lean_object* v___x_387_; 
lean_dec(v_s_382_);
lean_dec(v_d_381_);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v_e_380_);
lean_ctor_set(v___x_387_, 1, v_a_383_);
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(lean_object* v_a_388_, lean_object* v_b_389_, lean_object* v_x_390_){
_start:
{
if (lean_obj_tag(v_x_390_) == 0)
{
lean_dec(v_b_389_);
lean_dec_ref(v_a_388_);
return v_x_390_;
}
else
{
lean_object* v_key_391_; lean_object* v_value_392_; lean_object* v_tail_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_411_; 
v_key_391_ = lean_ctor_get(v_x_390_, 0);
v_value_392_ = lean_ctor_get(v_x_390_, 1);
v_tail_393_ = lean_ctor_get(v_x_390_, 2);
v_isSharedCheck_411_ = !lean_is_exclusive(v_x_390_);
if (v_isSharedCheck_411_ == 0)
{
v___x_395_ = v_x_390_;
v_isShared_396_ = v_isSharedCheck_411_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_tail_393_);
lean_inc(v_value_392_);
lean_inc(v_key_391_);
lean_dec(v_x_390_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_411_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v_fst_402_; lean_object* v_snd_403_; lean_object* v_fst_404_; lean_object* v_snd_405_; size_t v___x_406_; size_t v___x_407_; uint8_t v___x_408_; 
v_fst_402_ = lean_ctor_get(v_key_391_, 0);
v_snd_403_ = lean_ctor_get(v_key_391_, 1);
v_fst_404_ = lean_ctor_get(v_a_388_, 0);
v_snd_405_ = lean_ctor_get(v_a_388_, 1);
v___x_406_ = lean_unbox_usize(v_fst_402_);
v___x_407_ = lean_unbox_usize(v_fst_404_);
v___x_408_ = lean_usize_dec_eq(v___x_406_, v___x_407_);
if (v___x_408_ == 0)
{
goto v___jp_397_;
}
else
{
uint8_t v___x_409_; 
v___x_409_ = lean_nat_dec_eq(v_snd_403_, v_snd_405_);
if (v___x_409_ == 0)
{
goto v___jp_397_;
}
else
{
lean_object* v___x_410_; 
lean_del_object(v___x_395_);
lean_dec(v_value_392_);
lean_dec(v_key_391_);
v___x_410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_410_, 0, v_a_388_);
lean_ctor_set(v___x_410_, 1, v_b_389_);
lean_ctor_set(v___x_410_, 2, v_tail_393_);
return v___x_410_;
}
}
v___jp_397_:
{
lean_object* v___x_398_; lean_object* v___x_400_; 
v___x_398_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_388_, v_b_389_, v_tail_393_);
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 2, v___x_398_);
v___x_400_ = v___x_395_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_key_391_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_value_392_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v___x_398_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
return v___x_400_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(lean_object* v_a_412_, lean_object* v_x_413_){
_start:
{
if (lean_obj_tag(v_x_413_) == 0)
{
uint8_t v___x_414_; 
v___x_414_ = 0;
return v___x_414_;
}
else
{
lean_object* v_key_415_; lean_object* v_tail_416_; lean_object* v_fst_417_; lean_object* v_snd_418_; lean_object* v_fst_419_; lean_object* v_snd_420_; size_t v___x_421_; size_t v___x_422_; uint8_t v___x_423_; 
v_key_415_ = lean_ctor_get(v_x_413_, 0);
v_tail_416_ = lean_ctor_get(v_x_413_, 2);
v_fst_417_ = lean_ctor_get(v_key_415_, 0);
v_snd_418_ = lean_ctor_get(v_key_415_, 1);
v_fst_419_ = lean_ctor_get(v_a_412_, 0);
v_snd_420_ = lean_ctor_get(v_a_412_, 1);
v___x_421_ = lean_unbox_usize(v_fst_417_);
v___x_422_ = lean_unbox_usize(v_fst_419_);
v___x_423_ = lean_usize_dec_eq(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
v_x_413_ = v_tail_416_;
goto _start;
}
else
{
uint8_t v___x_425_; 
v___x_425_ = lean_nat_dec_eq(v_snd_418_, v_snd_420_);
if (v___x_425_ == 0)
{
v_x_413_ = v_tail_416_;
goto _start;
}
else
{
return v___x_425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg___boxed(lean_object* v_a_427_, lean_object* v_x_428_){
_start:
{
uint8_t v_res_429_; lean_object* v_r_430_; 
v_res_429_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_427_, v_x_428_);
lean_dec(v_x_428_);
lean_dec_ref(v_a_427_);
v_r_430_ = lean_box(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(lean_object* v_x_431_, lean_object* v_x_432_){
_start:
{
if (lean_obj_tag(v_x_432_) == 0)
{
return v_x_431_;
}
else
{
lean_object* v_key_433_; lean_object* v_value_434_; lean_object* v_tail_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_463_; 
v_key_433_ = lean_ctor_get(v_x_432_, 0);
v_value_434_ = lean_ctor_get(v_x_432_, 1);
v_tail_435_ = lean_ctor_get(v_x_432_, 2);
v_isSharedCheck_463_ = !lean_is_exclusive(v_x_432_);
if (v_isSharedCheck_463_ == 0)
{
v___x_437_ = v_x_432_;
v_isShared_438_ = v_isSharedCheck_463_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_tail_435_);
lean_inc(v_value_434_);
lean_inc(v_key_433_);
lean_dec(v_x_432_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_463_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v_fst_439_; lean_object* v_snd_440_; lean_object* v___x_441_; size_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint64_t v___x_447_; uint64_t v_fold_448_; uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; size_t v___x_452_; size_t v___x_453_; size_t v___x_454_; size_t v___x_455_; size_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_459_; 
v_fst_439_ = lean_ctor_get(v_key_433_, 0);
v_snd_440_ = lean_ctor_get(v_key_433_, 1);
v___x_441_ = lean_array_get_size(v_x_431_);
v___x_442_ = lean_unbox_usize(v_fst_439_);
v___x_443_ = lean_usize_to_uint64(v___x_442_);
v___x_444_ = lean_uint64_of_nat(v_snd_440_);
v___x_445_ = lean_uint64_mix_hash(v___x_443_, v___x_444_);
v___x_446_ = 32ULL;
v___x_447_ = lean_uint64_shift_right(v___x_445_, v___x_446_);
v_fold_448_ = lean_uint64_xor(v___x_445_, v___x_447_);
v___x_449_ = 16ULL;
v___x_450_ = lean_uint64_shift_right(v_fold_448_, v___x_449_);
v___x_451_ = lean_uint64_xor(v_fold_448_, v___x_450_);
v___x_452_ = lean_uint64_to_usize(v___x_451_);
v___x_453_ = lean_usize_of_nat(v___x_441_);
v___x_454_ = ((size_t)1ULL);
v___x_455_ = lean_usize_sub(v___x_453_, v___x_454_);
v___x_456_ = lean_usize_land(v___x_452_, v___x_455_);
v___x_457_ = lean_array_uget_borrowed(v_x_431_, v___x_456_);
lean_inc(v___x_457_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 2, v___x_457_);
v___x_459_ = v___x_437_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_key_433_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_value_434_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v___x_457_);
v___x_459_ = v_reuseFailAlloc_462_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; 
v___x_460_ = lean_array_uset(v_x_431_, v___x_456_, v___x_459_);
v_x_431_ = v___x_460_;
v_x_432_ = v_tail_435_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(lean_object* v_i_464_, lean_object* v_source_465_, lean_object* v_target_466_){
_start:
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = lean_array_get_size(v_source_465_);
v___x_468_ = lean_nat_dec_lt(v_i_464_, v___x_467_);
if (v___x_468_ == 0)
{
lean_dec_ref(v_source_465_);
lean_dec(v_i_464_);
return v_target_466_;
}
else
{
lean_object* v_es_469_; lean_object* v___x_470_; lean_object* v_source_471_; lean_object* v_target_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v_es_469_ = lean_array_fget(v_source_465_, v_i_464_);
v___x_470_ = lean_box(0);
v_source_471_ = lean_array_fset(v_source_465_, v_i_464_, v___x_470_);
v_target_472_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(v_target_466_, v_es_469_);
v___x_473_ = lean_unsigned_to_nat(1u);
v___x_474_ = lean_nat_add(v_i_464_, v___x_473_);
lean_dec(v_i_464_);
v_i_464_ = v___x_474_;
v_source_465_ = v_source_471_;
v_target_466_ = v_target_472_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(lean_object* v_data_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v_nbuckets_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_477_ = lean_array_get_size(v_data_476_);
v___x_478_ = lean_unsigned_to_nat(2u);
v_nbuckets_479_ = lean_nat_mul(v___x_477_, v___x_478_);
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = lean_box(0);
v___x_482_ = lean_mk_array(v_nbuckets_479_, v___x_481_);
v___x_483_ = lean_array_propagate_mark(v_data_476_, v___x_482_);
v___x_484_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(v___x_480_, v_data_476_, v___x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(lean_object* v_m_485_, lean_object* v_a_486_, lean_object* v_b_487_){
_start:
{
lean_object* v_size_488_; lean_object* v_buckets_489_; lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_537_; 
v_size_488_ = lean_ctor_get(v_m_485_, 0);
v_buckets_489_ = lean_ctor_get(v_m_485_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_m_485_);
if (v_isSharedCheck_537_ == 0)
{
v___x_491_ = v_m_485_;
v_isShared_492_ = v_isSharedCheck_537_;
goto v_resetjp_490_;
}
else
{
lean_inc(v_buckets_489_);
lean_inc(v_size_488_);
lean_dec(v_m_485_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_537_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v_fst_493_; lean_object* v_snd_494_; lean_object* v___x_495_; size_t v___x_496_; uint64_t v___x_497_; uint64_t v___x_498_; uint64_t v___x_499_; uint64_t v___x_500_; uint64_t v___x_501_; uint64_t v_fold_502_; uint64_t v___x_503_; uint64_t v___x_504_; uint64_t v___x_505_; size_t v___x_506_; size_t v___x_507_; size_t v___x_508_; size_t v___x_509_; size_t v___x_510_; lean_object* v_bkt_511_; uint8_t v___x_512_; 
v_fst_493_ = lean_ctor_get(v_a_486_, 0);
v_snd_494_ = lean_ctor_get(v_a_486_, 1);
v___x_495_ = lean_array_get_size(v_buckets_489_);
v___x_496_ = lean_unbox_usize(v_fst_493_);
v___x_497_ = lean_usize_to_uint64(v___x_496_);
v___x_498_ = lean_uint64_of_nat(v_snd_494_);
v___x_499_ = lean_uint64_mix_hash(v___x_497_, v___x_498_);
v___x_500_ = 32ULL;
v___x_501_ = lean_uint64_shift_right(v___x_499_, v___x_500_);
v_fold_502_ = lean_uint64_xor(v___x_499_, v___x_501_);
v___x_503_ = 16ULL;
v___x_504_ = lean_uint64_shift_right(v_fold_502_, v___x_503_);
v___x_505_ = lean_uint64_xor(v_fold_502_, v___x_504_);
v___x_506_ = lean_uint64_to_usize(v___x_505_);
v___x_507_ = lean_usize_of_nat(v___x_495_);
v___x_508_ = ((size_t)1ULL);
v___x_509_ = lean_usize_sub(v___x_507_, v___x_508_);
v___x_510_ = lean_usize_land(v___x_506_, v___x_509_);
v_bkt_511_ = lean_array_uget_borrowed(v_buckets_489_, v___x_510_);
v___x_512_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_486_, v_bkt_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v_size_x27_514_; lean_object* v___x_515_; lean_object* v_buckets_x27_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_513_ = lean_unsigned_to_nat(1u);
v_size_x27_514_ = lean_nat_add(v_size_488_, v___x_513_);
lean_dec(v_size_488_);
lean_inc(v_bkt_511_);
v___x_515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_515_, 0, v_a_486_);
lean_ctor_set(v___x_515_, 1, v_b_487_);
lean_ctor_set(v___x_515_, 2, v_bkt_511_);
v_buckets_x27_516_ = lean_array_uset(v_buckets_489_, v___x_510_, v___x_515_);
v___x_517_ = lean_unsigned_to_nat(4u);
v___x_518_ = lean_nat_mul(v_size_x27_514_, v___x_517_);
v___x_519_ = lean_unsigned_to_nat(3u);
v___x_520_ = lean_nat_div(v___x_518_, v___x_519_);
lean_dec(v___x_518_);
v___x_521_ = lean_array_get_size(v_buckets_x27_516_);
v___x_522_ = lean_nat_dec_le(v___x_520_, v___x_521_);
lean_dec(v___x_520_);
if (v___x_522_ == 0)
{
lean_object* v_val_523_; lean_object* v___x_525_; 
v_val_523_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(v_buckets_x27_516_);
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 1, v_val_523_);
lean_ctor_set(v___x_491_, 0, v_size_x27_514_);
v___x_525_ = v___x_491_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_size_x27_514_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_val_523_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
else
{
lean_object* v___x_528_; 
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 1, v_buckets_x27_516_);
lean_ctor_set(v___x_491_, 0, v_size_x27_514_);
v___x_528_ = v___x_491_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_size_x27_514_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_buckets_x27_516_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
else
{
lean_object* v___x_530_; lean_object* v_buckets_x27_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
lean_inc(v_bkt_511_);
v___x_530_ = lean_box(0);
v_buckets_x27_531_ = lean_array_uset(v_buckets_489_, v___x_510_, v___x_530_);
v___x_532_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_486_, v_b_487_, v_bkt_511_);
v___x_533_ = lean_array_uset(v_buckets_x27_531_, v___x_510_, v___x_532_);
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 1, v___x_533_);
v___x_535_ = v___x_491_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_size_488_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(lean_object* v_a_538_, lean_object* v_x_539_){
_start:
{
if (lean_obj_tag(v_x_539_) == 0)
{
lean_object* v___x_540_; 
v___x_540_ = lean_box(0);
return v___x_540_;
}
else
{
lean_object* v_key_541_; lean_object* v_value_542_; lean_object* v_tail_543_; lean_object* v_fst_544_; lean_object* v_snd_545_; lean_object* v_fst_546_; lean_object* v_snd_547_; size_t v___x_548_; size_t v___x_549_; uint8_t v___x_550_; 
v_key_541_ = lean_ctor_get(v_x_539_, 0);
v_value_542_ = lean_ctor_get(v_x_539_, 1);
v_tail_543_ = lean_ctor_get(v_x_539_, 2);
v_fst_544_ = lean_ctor_get(v_key_541_, 0);
v_snd_545_ = lean_ctor_get(v_key_541_, 1);
v_fst_546_ = lean_ctor_get(v_a_538_, 0);
v_snd_547_ = lean_ctor_get(v_a_538_, 1);
v___x_548_ = lean_unbox_usize(v_fst_544_);
v___x_549_ = lean_unbox_usize(v_fst_546_);
v___x_550_ = lean_usize_dec_eq(v___x_548_, v___x_549_);
if (v___x_550_ == 0)
{
v_x_539_ = v_tail_543_;
goto _start;
}
else
{
uint8_t v___x_552_; 
v___x_552_ = lean_nat_dec_eq(v_snd_545_, v_snd_547_);
if (v___x_552_ == 0)
{
v_x_539_ = v_tail_543_;
goto _start;
}
else
{
lean_object* v___x_554_; 
lean_inc(v_value_542_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v_value_542_);
return v___x_554_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg___boxed(lean_object* v_a_555_, lean_object* v_x_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_555_, v_x_556_);
lean_dec(v_x_556_);
lean_dec_ref(v_a_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(lean_object* v_m_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_buckets_560_; lean_object* v_fst_561_; lean_object* v_snd_562_; lean_object* v___x_563_; size_t v___x_564_; uint64_t v___x_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint64_t v_fold_570_; uint64_t v___x_571_; uint64_t v___x_572_; uint64_t v___x_573_; size_t v___x_574_; size_t v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v_buckets_560_ = lean_ctor_get(v_m_558_, 1);
v_fst_561_ = lean_ctor_get(v_a_559_, 0);
v_snd_562_ = lean_ctor_get(v_a_559_, 1);
v___x_563_ = lean_array_get_size(v_buckets_560_);
v___x_564_ = lean_unbox_usize(v_fst_561_);
v___x_565_ = lean_usize_to_uint64(v___x_564_);
v___x_566_ = lean_uint64_of_nat(v_snd_562_);
v___x_567_ = lean_uint64_mix_hash(v___x_565_, v___x_566_);
v___x_568_ = 32ULL;
v___x_569_ = lean_uint64_shift_right(v___x_567_, v___x_568_);
v_fold_570_ = lean_uint64_xor(v___x_567_, v___x_569_);
v___x_571_ = 16ULL;
v___x_572_ = lean_uint64_shift_right(v_fold_570_, v___x_571_);
v___x_573_ = lean_uint64_xor(v_fold_570_, v___x_572_);
v___x_574_ = lean_uint64_to_usize(v___x_573_);
v___x_575_ = lean_usize_of_nat(v___x_563_);
v___x_576_ = ((size_t)1ULL);
v___x_577_ = lean_usize_sub(v___x_575_, v___x_576_);
v___x_578_ = lean_usize_land(v___x_574_, v___x_577_);
v___x_579_ = lean_array_uget_borrowed(v_buckets_560_, v___x_578_);
v___x_580_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_559_, v___x_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg___boxed(lean_object* v_m_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_m_581_, v_a_582_);
lean_dec_ref(v_a_582_);
lean_dec_ref(v_m_581_);
return v_res_583_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(lean_object* v_as_584_, size_t v_i_585_, size_t v_stop_586_){
_start:
{
uint8_t v___x_587_; 
v___x_587_ = lean_usize_dec_eq(v_i_585_, v_stop_586_);
if (v___x_587_ == 0)
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = lean_array_uget_borrowed(v_as_584_, v_i_585_);
v___x_589_ = l_Lean_Expr_hasLooseBVars(v___x_588_);
if (v___x_589_ == 0)
{
size_t v___x_590_; size_t v___x_591_; 
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_add(v_i_585_, v___x_590_);
v_i_585_ = v___x_591_;
goto _start;
}
else
{
return v___x_589_;
}
}
else
{
uint8_t v___x_593_; 
v___x_593_ = 0;
return v___x_593_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4___boxed(lean_object* v_as_594_, lean_object* v_i_595_, lean_object* v_stop_596_){
_start:
{
size_t v_i_boxed_597_; size_t v_stop_boxed_598_; uint8_t v_res_599_; lean_object* v_r_600_; 
v_i_boxed_597_ = lean_unbox_usize(v_i_595_);
lean_dec(v_i_595_);
v_stop_boxed_598_ = lean_unbox_usize(v_stop_596_);
lean_dec(v_stop_596_);
v_res_599_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_RawTerm_betaMemo_spec__4(v_as_594_, v_i_boxed_597_, v_stop_boxed_598_);
lean_dec_ref(v_as_594_);
v_r_600_ = lean_box(v_res_599_);
return v_r_600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(lean_object* v___x_601_, lean_object* v_a_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_fst_604_; lean_object* v_snd_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_630_; 
v_fst_604_ = lean_ctor_get(v_a_602_, 0);
v_snd_605_ = lean_ctor_get(v_a_602_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v_a_602_);
if (v_isSharedCheck_630_ == 0)
{
v___x_607_ = v_a_602_;
v_isShared_608_ = v_isSharedCheck_630_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_snd_605_);
lean_inc(v_fst_604_);
lean_dec(v_a_602_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_630_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
uint8_t v___x_609_; 
v___x_609_ = lean_nat_dec_le(v___x_601_, v_snd_605_);
if (v___x_609_ == 0)
{
switch(lean_obj_tag(v_fst_604_))
{
case 6:
{
lean_object* v_body_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_614_; 
v_body_610_ = lean_ctor_get(v_fst_604_, 2);
lean_inc_ref(v_body_610_);
lean_dec_ref_known(v_fst_604_, 3);
v___x_611_ = lean_unsigned_to_nat(1u);
v___x_612_ = lean_nat_add(v_snd_605_, v___x_611_);
lean_dec(v_snd_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 1, v___x_612_);
lean_ctor_set(v___x_607_, 0, v_body_610_);
v___x_614_ = v___x_607_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_body_610_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v___x_612_);
v___x_614_ = v_reuseFailAlloc_616_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
v_a_602_ = v___x_614_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_617_; lean_object* v___x_619_; 
v_expr_617_ = lean_ctor_get(v_fst_604_, 1);
lean_inc_ref(v_expr_617_);
lean_dec_ref_known(v_fst_604_, 2);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v_expr_617_);
v___x_619_ = v___x_607_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_expr_617_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_snd_605_);
v___x_619_ = v_reuseFailAlloc_621_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
v_a_602_ = v___x_619_;
goto _start;
}
}
default: 
{
lean_object* v___x_623_; 
if (v_isShared_608_ == 0)
{
v___x_623_ = v___x_607_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_fst_604_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_snd_605_);
v___x_623_ = v_reuseFailAlloc_625_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_624_; 
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set(v___x_624_, 1, v___y_603_);
return v___x_624_;
}
}
}
}
else
{
lean_object* v___x_627_; 
if (v_isShared_608_ == 0)
{
v___x_627_ = v___x_607_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_fst_604_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_snd_605_);
v___x_627_ = v_reuseFailAlloc_629_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; 
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v___y_603_);
return v___x_628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg___boxed(lean_object* v___x_631_, lean_object* v_a_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(v___x_631_, v_a_632_, v___y_633_);
lean_dec(v___x_631_);
return v_res_634_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0(void){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v___x_635_ = lean_box(0);
v___x_636_ = lean_unsigned_to_nat(16u);
v___x_637_ = lean_mk_array(v___x_636_, v___x_635_);
return v___x_637_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1(void){
_start:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_638_ = lean_obj_once(&l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0, &l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0_once, _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__0);
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v___x_638_);
return v___x_640_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0(void){
_start:
{
lean_object* v___x_641_; lean_object* v_dummy_642_; 
v___x_641_ = lean_box(0);
v_dummy_642_ = l_Lean_Expr_sort___override(v___x_641_);
return v_dummy_642_;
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(lean_object* v_subst_706_, uint8_t v_betaHead_707_, lean_object* v_e_708_, lean_object* v_off_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v___x_712_; uint8_t v___x_713_; 
v___x_712_ = l_Lean_Expr_looseBVarRange(v_e_708_);
v___x_713_ = lean_nat_dec_le(v___x_712_, v_off_709_);
lean_dec(v___x_712_);
if (v___x_713_ == 0)
{
size_t v___x_714_; lean_object* v___x_715_; lean_object* v_key_716_; lean_object* v_r_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___x_724_; 
v___x_714_ = lean_ptr_addr(v_e_708_);
v___x_715_ = lean_box_usize(v___x_714_);
lean_inc(v_off_709_);
v_key_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_716_, 0, v___x_715_);
lean_ctor_set(v_key_716_, 1, v_off_709_);
v___x_724_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_a_710_, v_key_716_);
if (lean_obj_tag(v___x_724_) == 1)
{
lean_object* v_val_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
lean_dec_ref_known(v_key_716_, 2);
lean_dec(v_off_709_);
lean_dec_ref(v_e_708_);
v_val_725_ = lean_ctor_get(v___x_724_, 0);
lean_inc(v_val_725_);
lean_dec_ref_known(v___x_724_, 1);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v_val_725_);
lean_ctor_set(v___x_726_, 1, v_a_710_);
v___x_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
lean_ctor_set(v___x_727_, 1, v_a_711_);
return v___x_727_;
}
else
{
lean_object* v___x_728_; 
lean_dec(v___x_724_);
v___x_728_ = lean_array_get_size(v_subst_706_);
switch(lean_obj_tag(v_e_708_))
{
case 0:
{
lean_object* v_deBruijnIndex_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v_deBruijnIndex_729_ = lean_ctor_get(v_e_708_, 0);
lean_inc(v_deBruijnIndex_729_);
lean_dec_ref_known(v_e_708_, 1);
v___x_730_ = lean_nat_sub(v_deBruijnIndex_729_, v_off_709_);
v___x_731_ = lean_nat_dec_lt(v___x_730_, v___x_728_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; 
lean_dec(v___x_730_);
lean_dec(v_off_709_);
v___x_732_ = lean_nat_sub(v_deBruijnIndex_729_, v___x_728_);
lean_dec(v_deBruijnIndex_729_);
v___x_733_ = l_Lean_mkBVar(v___x_732_);
v_r_718_ = v___x_733_;
v___y_719_ = v_a_710_;
v___y_720_ = v_a_711_;
goto v___jp_717_;
}
else
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v_fst_741_; lean_object* v_snd_742_; 
lean_dec(v_deBruijnIndex_729_);
v___x_734_ = l_Lean_instInhabitedExpr;
v___x_735_ = lean_unsigned_to_nat(1u);
v___x_736_ = lean_nat_sub(v___x_728_, v___x_735_);
v___x_737_ = lean_nat_sub(v___x_736_, v___x_730_);
lean_dec(v___x_730_);
lean_dec(v___x_736_);
v___x_738_ = lean_array_get_borrowed(v___x_734_, v_subst_706_, v___x_737_);
lean_dec(v___x_737_);
v___x_739_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_738_);
v___x_740_ = l_Lean_Elab_RawTerm_liftMemo(v___x_738_, v_off_709_, v___x_739_, v_a_711_);
v_fst_741_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_fst_741_);
v_snd_742_ = lean_ctor_get(v___x_740_, 1);
lean_inc(v_snd_742_);
lean_dec_ref(v___x_740_);
v_r_718_ = v_fst_741_;
v___y_719_ = v_a_710_;
v___y_720_ = v_snd_742_;
goto v___jp_717_;
}
}
case 5:
{
lean_object* v_fn_743_; lean_object* v_arg_744_; lean_object* v___y_746_; lean_object* v___y_747_; 
v_fn_743_ = lean_ctor_get(v_e_708_, 0);
v_arg_744_ = lean_ctor_get(v_e_708_, 1);
if (v_betaHead_707_ == 0)
{
v___y_746_ = v_a_710_;
v___y_747_ = v_a_711_;
goto v___jp_745_;
}
else
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Expr_getAppFn(v_e_708_);
if (lean_obj_tag(v___x_766_) == 0)
{
lean_object* v_deBruijnIndex_767_; uint8_t v___x_768_; 
v_deBruijnIndex_767_ = lean_ctor_get(v___x_766_, 0);
v___x_768_ = lean_nat_dec_le(v_off_709_, v_deBruijnIndex_767_);
if (v___x_768_ == 0)
{
lean_dec_ref_known(v___x_766_, 1);
v___y_746_ = v_a_710_;
v___y_747_ = v_a_711_;
goto v___jp_745_;
}
else
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = lean_nat_sub(v_deBruijnIndex_767_, v_off_709_);
v___x_770_ = lean_nat_dec_lt(v___x_769_, v___x_728_);
lean_dec(v___x_769_);
if (v___x_770_ == 0)
{
lean_dec_ref_known(v___x_766_, 1);
v___y_746_ = v_a_710_;
v___y_747_ = v_a_711_;
goto v___jp_745_;
}
else
{
lean_object* v___x_771_; lean_object* v_fst_772_; lean_object* v_snd_773_; lean_object* v_fst_774_; lean_object* v_snd_775_; uint8_t v___x_776_; 
lean_inc(v_off_709_);
v___x_771_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v___x_766_, v_off_709_, v_a_710_, v_a_711_);
v_fst_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_fst_772_);
v_snd_773_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_snd_773_);
lean_dec_ref(v___x_771_);
v_fst_774_ = lean_ctor_get(v_fst_772_, 0);
lean_inc(v_fst_774_);
v_snd_775_ = lean_ctor_get(v_fst_772_, 1);
lean_inc(v_snd_775_);
lean_dec(v_fst_772_);
v___x_776_ = l_Lean_Expr_isLambda(v_fst_774_);
if (v___x_776_ == 0)
{
lean_dec(v_fst_774_);
v___y_746_ = v_snd_775_;
v___y_747_ = v_snd_773_;
goto v___jp_745_;
}
else
{
lean_object* v_dummy_777_; lean_object* v_nargs_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; size_t v_sz_783_; size_t v___x_784_; lean_object* v___x_785_; lean_object* v_fst_786_; lean_object* v_snd_787_; lean_object* v_fst_788_; lean_object* v_snd_789_; lean_object* v___x_790_; lean_object* v_fst_791_; lean_object* v_snd_792_; 
v_dummy_777_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0, &l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0_once, _init_l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___closed__0);
v_nargs_778_ = l_Lean_Expr_getAppNumArgs(v_e_708_);
lean_inc(v_nargs_778_);
v___x_779_ = lean_mk_array(v_nargs_778_, v_dummy_777_);
v___x_780_ = lean_unsigned_to_nat(1u);
v___x_781_ = lean_nat_sub(v_nargs_778_, v___x_780_);
lean_dec(v_nargs_778_);
v___x_782_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_708_, v___x_779_, v___x_781_);
v_sz_783_ = lean_array_size(v___x_782_);
v___x_784_ = ((size_t)0ULL);
v___x_785_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(v_subst_706_, v_betaHead_707_, v_off_709_, v_sz_783_, v___x_784_, v___x_782_, v_snd_775_, v_snd_773_);
v_fst_786_ = lean_ctor_get(v___x_785_, 0);
lean_inc(v_fst_786_);
v_snd_787_ = lean_ctor_get(v___x_785_, 1);
lean_inc(v_snd_787_);
lean_dec_ref(v___x_785_);
v_fst_788_ = lean_ctor_get(v_fst_786_, 0);
lean_inc(v_fst_788_);
v_snd_789_ = lean_ctor_get(v_fst_786_, 1);
lean_inc(v_snd_789_);
lean_dec(v_fst_786_);
v___x_790_ = l_Lean_Elab_RawTerm_betaMemo(v_fst_774_, v_fst_788_, v_snd_787_);
v_fst_791_ = lean_ctor_get(v___x_790_, 0);
lean_inc(v_fst_791_);
v_snd_792_ = lean_ctor_get(v___x_790_, 1);
lean_inc(v_snd_792_);
lean_dec_ref(v___x_790_);
v_r_718_ = v_fst_791_;
v___y_719_ = v_snd_789_;
v___y_720_ = v_snd_792_;
goto v___jp_717_;
}
}
}
}
else
{
lean_dec_ref(v___x_766_);
v___y_746_ = v_a_710_;
v___y_747_ = v_a_711_;
goto v___jp_745_;
}
}
v___jp_745_:
{
lean_object* v___x_748_; lean_object* v_fst_749_; lean_object* v_snd_750_; lean_object* v_fst_751_; lean_object* v_snd_752_; lean_object* v___x_753_; lean_object* v_fst_754_; lean_object* v_snd_755_; lean_object* v_fst_756_; lean_object* v_snd_757_; size_t v___x_758_; size_t v___x_759_; uint8_t v___x_760_; 
lean_inc(v_off_709_);
lean_inc_ref(v_fn_743_);
v___x_748_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_fn_743_, v_off_709_, v___y_746_, v___y_747_);
v_fst_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_fst_749_);
v_snd_750_ = lean_ctor_get(v___x_748_, 1);
lean_inc(v_snd_750_);
lean_dec_ref(v___x_748_);
v_fst_751_ = lean_ctor_get(v_fst_749_, 0);
lean_inc(v_fst_751_);
v_snd_752_ = lean_ctor_get(v_fst_749_, 1);
lean_inc(v_snd_752_);
lean_dec(v_fst_749_);
lean_inc_ref(v_arg_744_);
v___x_753_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_arg_744_, v_off_709_, v_snd_752_, v_snd_750_);
v_fst_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_fst_754_);
v_snd_755_ = lean_ctor_get(v___x_753_, 1);
lean_inc(v_snd_755_);
lean_dec_ref(v___x_753_);
v_fst_756_ = lean_ctor_get(v_fst_754_, 0);
lean_inc(v_fst_756_);
v_snd_757_ = lean_ctor_get(v_fst_754_, 1);
lean_inc(v_snd_757_);
lean_dec(v_fst_754_);
v___x_758_ = lean_ptr_addr(v_fn_743_);
v___x_759_ = lean_ptr_addr(v_fst_751_);
v___x_760_ = lean_usize_dec_eq(v___x_758_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; 
lean_dec_ref_known(v_e_708_, 2);
v___x_761_ = l_Lean_Expr_app___override(v_fst_751_, v_fst_756_);
v_r_718_ = v___x_761_;
v___y_719_ = v_snd_757_;
v___y_720_ = v_snd_755_;
goto v___jp_717_;
}
else
{
size_t v___x_762_; size_t v___x_763_; uint8_t v___x_764_; 
v___x_762_ = lean_ptr_addr(v_arg_744_);
v___x_763_ = lean_ptr_addr(v_fst_756_);
v___x_764_ = lean_usize_dec_eq(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; 
lean_dec_ref_known(v_e_708_, 2);
v___x_765_ = l_Lean_Expr_app___override(v_fst_751_, v_fst_756_);
v_r_718_ = v___x_765_;
v___y_719_ = v_snd_757_;
v___y_720_ = v_snd_755_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_756_);
lean_dec(v_fst_751_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_757_;
v___y_720_ = v_snd_755_;
goto v___jp_717_;
}
}
}
}
case 6:
{
lean_object* v_binderName_793_; lean_object* v_binderType_794_; lean_object* v_body_795_; uint8_t v_binderInfo_796_; lean_object* v___x_797_; lean_object* v_fst_798_; lean_object* v_snd_799_; lean_object* v_fst_800_; lean_object* v_snd_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v_fst_805_; lean_object* v_snd_806_; lean_object* v_fst_807_; lean_object* v_snd_808_; size_t v___x_809_; size_t v___x_810_; uint8_t v___x_811_; 
v_binderName_793_ = lean_ctor_get(v_e_708_, 0);
v_binderType_794_ = lean_ctor_get(v_e_708_, 1);
v_body_795_ = lean_ctor_get(v_e_708_, 2);
v_binderInfo_796_ = lean_ctor_get_uint8(v_e_708_, sizeof(void*)*3 + 8);
lean_inc(v_off_709_);
lean_inc_ref(v_binderType_794_);
v___x_797_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_binderType_794_, v_off_709_, v_a_710_, v_a_711_);
v_fst_798_ = lean_ctor_get(v___x_797_, 0);
lean_inc(v_fst_798_);
v_snd_799_ = lean_ctor_get(v___x_797_, 1);
lean_inc(v_snd_799_);
lean_dec_ref(v___x_797_);
v_fst_800_ = lean_ctor_get(v_fst_798_, 0);
lean_inc(v_fst_800_);
v_snd_801_ = lean_ctor_get(v_fst_798_, 1);
lean_inc(v_snd_801_);
lean_dec(v_fst_798_);
v___x_802_ = lean_unsigned_to_nat(1u);
v___x_803_ = lean_nat_add(v_off_709_, v___x_802_);
lean_dec(v_off_709_);
lean_inc_ref(v_body_795_);
v___x_804_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_body_795_, v___x_803_, v_snd_801_, v_snd_799_);
v_fst_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_fst_805_);
v_snd_806_ = lean_ctor_get(v___x_804_, 1);
lean_inc(v_snd_806_);
lean_dec_ref(v___x_804_);
v_fst_807_ = lean_ctor_get(v_fst_805_, 0);
lean_inc(v_fst_807_);
v_snd_808_ = lean_ctor_get(v_fst_805_, 1);
lean_inc(v_snd_808_);
lean_dec(v_fst_805_);
v___x_809_ = lean_ptr_addr(v_binderType_794_);
v___x_810_ = lean_ptr_addr(v_fst_800_);
v___x_811_ = lean_usize_dec_eq(v___x_809_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; 
lean_inc(v_binderName_793_);
lean_dec_ref_known(v_e_708_, 3);
v___x_812_ = l_Lean_Expr_lam___override(v_binderName_793_, v_fst_800_, v_fst_807_, v_binderInfo_796_);
v_r_718_ = v___x_812_;
v___y_719_ = v_snd_808_;
v___y_720_ = v_snd_806_;
goto v___jp_717_;
}
else
{
size_t v___x_813_; size_t v___x_814_; uint8_t v___x_815_; 
v___x_813_ = lean_ptr_addr(v_body_795_);
v___x_814_ = lean_ptr_addr(v_fst_807_);
v___x_815_ = lean_usize_dec_eq(v___x_813_, v___x_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; 
lean_inc(v_binderName_793_);
lean_dec_ref_known(v_e_708_, 3);
v___x_816_ = l_Lean_Expr_lam___override(v_binderName_793_, v_fst_800_, v_fst_807_, v_binderInfo_796_);
v_r_718_ = v___x_816_;
v___y_719_ = v_snd_808_;
v___y_720_ = v_snd_806_;
goto v___jp_717_;
}
else
{
uint8_t v___x_817_; 
v___x_817_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_796_, v_binderInfo_796_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; 
lean_inc(v_binderName_793_);
lean_dec_ref_known(v_e_708_, 3);
v___x_818_ = l_Lean_Expr_lam___override(v_binderName_793_, v_fst_800_, v_fst_807_, v_binderInfo_796_);
v_r_718_ = v___x_818_;
v___y_719_ = v_snd_808_;
v___y_720_ = v_snd_806_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_807_);
lean_dec(v_fst_800_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_808_;
v___y_720_ = v_snd_806_;
goto v___jp_717_;
}
}
}
}
case 7:
{
lean_object* v_binderName_819_; lean_object* v_binderType_820_; lean_object* v_body_821_; uint8_t v_binderInfo_822_; lean_object* v___x_823_; lean_object* v_fst_824_; lean_object* v_snd_825_; lean_object* v_fst_826_; lean_object* v_snd_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v_fst_831_; lean_object* v_snd_832_; lean_object* v_fst_833_; lean_object* v_snd_834_; size_t v___x_835_; size_t v___x_836_; uint8_t v___x_837_; 
v_binderName_819_ = lean_ctor_get(v_e_708_, 0);
v_binderType_820_ = lean_ctor_get(v_e_708_, 1);
v_body_821_ = lean_ctor_get(v_e_708_, 2);
v_binderInfo_822_ = lean_ctor_get_uint8(v_e_708_, sizeof(void*)*3 + 8);
lean_inc(v_off_709_);
lean_inc_ref(v_binderType_820_);
v___x_823_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_binderType_820_, v_off_709_, v_a_710_, v_a_711_);
v_fst_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_fst_824_);
v_snd_825_ = lean_ctor_get(v___x_823_, 1);
lean_inc(v_snd_825_);
lean_dec_ref(v___x_823_);
v_fst_826_ = lean_ctor_get(v_fst_824_, 0);
lean_inc(v_fst_826_);
v_snd_827_ = lean_ctor_get(v_fst_824_, 1);
lean_inc(v_snd_827_);
lean_dec(v_fst_824_);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = lean_nat_add(v_off_709_, v___x_828_);
lean_dec(v_off_709_);
lean_inc_ref(v_body_821_);
v___x_830_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_body_821_, v___x_829_, v_snd_827_, v_snd_825_);
v_fst_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_fst_831_);
v_snd_832_ = lean_ctor_get(v___x_830_, 1);
lean_inc(v_snd_832_);
lean_dec_ref(v___x_830_);
v_fst_833_ = lean_ctor_get(v_fst_831_, 0);
lean_inc(v_fst_833_);
v_snd_834_ = lean_ctor_get(v_fst_831_, 1);
lean_inc(v_snd_834_);
lean_dec(v_fst_831_);
v___x_835_ = lean_ptr_addr(v_binderType_820_);
v___x_836_ = lean_ptr_addr(v_fst_826_);
v___x_837_ = lean_usize_dec_eq(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
lean_inc(v_binderName_819_);
lean_dec_ref_known(v_e_708_, 3);
v___x_838_ = l_Lean_Expr_forallE___override(v_binderName_819_, v_fst_826_, v_fst_833_, v_binderInfo_822_);
v_r_718_ = v___x_838_;
v___y_719_ = v_snd_834_;
v___y_720_ = v_snd_832_;
goto v___jp_717_;
}
else
{
size_t v___x_839_; size_t v___x_840_; uint8_t v___x_841_; 
v___x_839_ = lean_ptr_addr(v_body_821_);
v___x_840_ = lean_ptr_addr(v_fst_833_);
v___x_841_ = lean_usize_dec_eq(v___x_839_, v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
lean_inc(v_binderName_819_);
lean_dec_ref_known(v_e_708_, 3);
v___x_842_ = l_Lean_Expr_forallE___override(v_binderName_819_, v_fst_826_, v_fst_833_, v_binderInfo_822_);
v_r_718_ = v___x_842_;
v___y_719_ = v_snd_834_;
v___y_720_ = v_snd_832_;
goto v___jp_717_;
}
else
{
uint8_t v___x_843_; 
v___x_843_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_822_, v_binderInfo_822_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; 
lean_inc(v_binderName_819_);
lean_dec_ref_known(v_e_708_, 3);
v___x_844_ = l_Lean_Expr_forallE___override(v_binderName_819_, v_fst_826_, v_fst_833_, v_binderInfo_822_);
v_r_718_ = v___x_844_;
v___y_719_ = v_snd_834_;
v___y_720_ = v_snd_832_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_833_);
lean_dec(v_fst_826_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_834_;
v___y_720_ = v_snd_832_;
goto v___jp_717_;
}
}
}
}
case 8:
{
lean_object* v_declName_845_; lean_object* v_type_846_; lean_object* v_value_847_; lean_object* v_body_848_; uint8_t v_nondep_849_; lean_object* v___x_850_; lean_object* v_fst_851_; lean_object* v_snd_852_; lean_object* v_fst_853_; lean_object* v_snd_854_; lean_object* v___x_855_; lean_object* v_fst_856_; lean_object* v_snd_857_; lean_object* v_fst_858_; lean_object* v_snd_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v_fst_863_; lean_object* v_snd_864_; lean_object* v_fst_865_; lean_object* v_snd_866_; size_t v___x_867_; size_t v___x_868_; uint8_t v___x_869_; 
v_declName_845_ = lean_ctor_get(v_e_708_, 0);
v_type_846_ = lean_ctor_get(v_e_708_, 1);
v_value_847_ = lean_ctor_get(v_e_708_, 2);
v_body_848_ = lean_ctor_get(v_e_708_, 3);
v_nondep_849_ = lean_ctor_get_uint8(v_e_708_, sizeof(void*)*4 + 8);
lean_inc_n(v_off_709_, 2);
lean_inc_ref(v_type_846_);
v___x_850_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_type_846_, v_off_709_, v_a_710_, v_a_711_);
v_fst_851_ = lean_ctor_get(v___x_850_, 0);
lean_inc(v_fst_851_);
v_snd_852_ = lean_ctor_get(v___x_850_, 1);
lean_inc(v_snd_852_);
lean_dec_ref(v___x_850_);
v_fst_853_ = lean_ctor_get(v_fst_851_, 0);
lean_inc(v_fst_853_);
v_snd_854_ = lean_ctor_get(v_fst_851_, 1);
lean_inc(v_snd_854_);
lean_dec(v_fst_851_);
lean_inc_ref(v_value_847_);
v___x_855_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_value_847_, v_off_709_, v_snd_854_, v_snd_852_);
v_fst_856_ = lean_ctor_get(v___x_855_, 0);
lean_inc(v_fst_856_);
v_snd_857_ = lean_ctor_get(v___x_855_, 1);
lean_inc(v_snd_857_);
lean_dec_ref(v___x_855_);
v_fst_858_ = lean_ctor_get(v_fst_856_, 0);
lean_inc(v_fst_858_);
v_snd_859_ = lean_ctor_get(v_fst_856_, 1);
lean_inc(v_snd_859_);
lean_dec(v_fst_856_);
v___x_860_ = lean_unsigned_to_nat(1u);
v___x_861_ = lean_nat_add(v_off_709_, v___x_860_);
lean_dec(v_off_709_);
lean_inc_ref(v_body_848_);
v___x_862_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_body_848_, v___x_861_, v_snd_859_, v_snd_857_);
v_fst_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_fst_863_);
v_snd_864_ = lean_ctor_get(v___x_862_, 1);
lean_inc(v_snd_864_);
lean_dec_ref(v___x_862_);
v_fst_865_ = lean_ctor_get(v_fst_863_, 0);
lean_inc(v_fst_865_);
v_snd_866_ = lean_ctor_get(v_fst_863_, 1);
lean_inc(v_snd_866_);
lean_dec(v_fst_863_);
v___x_867_ = lean_ptr_addr(v_type_846_);
v___x_868_ = lean_ptr_addr(v_fst_853_);
v___x_869_ = lean_usize_dec_eq(v___x_867_, v___x_868_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; 
lean_inc(v_declName_845_);
lean_dec_ref_known(v_e_708_, 4);
v___x_870_ = l_Lean_Expr_letE___override(v_declName_845_, v_fst_853_, v_fst_858_, v_fst_865_, v_nondep_849_);
v_r_718_ = v___x_870_;
v___y_719_ = v_snd_866_;
v___y_720_ = v_snd_864_;
goto v___jp_717_;
}
else
{
size_t v___x_871_; size_t v___x_872_; uint8_t v___x_873_; 
v___x_871_ = lean_ptr_addr(v_value_847_);
v___x_872_ = lean_ptr_addr(v_fst_858_);
v___x_873_ = lean_usize_dec_eq(v___x_871_, v___x_872_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; 
lean_inc(v_declName_845_);
lean_dec_ref_known(v_e_708_, 4);
v___x_874_ = l_Lean_Expr_letE___override(v_declName_845_, v_fst_853_, v_fst_858_, v_fst_865_, v_nondep_849_);
v_r_718_ = v___x_874_;
v___y_719_ = v_snd_866_;
v___y_720_ = v_snd_864_;
goto v___jp_717_;
}
else
{
size_t v___x_875_; size_t v___x_876_; uint8_t v___x_877_; 
v___x_875_ = lean_ptr_addr(v_body_848_);
v___x_876_ = lean_ptr_addr(v_fst_865_);
v___x_877_ = lean_usize_dec_eq(v___x_875_, v___x_876_);
if (v___x_877_ == 0)
{
lean_object* v___x_878_; 
lean_inc(v_declName_845_);
lean_dec_ref_known(v_e_708_, 4);
v___x_878_ = l_Lean_Expr_letE___override(v_declName_845_, v_fst_853_, v_fst_858_, v_fst_865_, v_nondep_849_);
v_r_718_ = v___x_878_;
v___y_719_ = v_snd_866_;
v___y_720_ = v_snd_864_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_865_);
lean_dec(v_fst_858_);
lean_dec(v_fst_853_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_866_;
v___y_720_ = v_snd_864_;
goto v___jp_717_;
}
}
}
}
case 10:
{
lean_object* v_data_879_; lean_object* v_expr_880_; lean_object* v___x_881_; lean_object* v_fst_882_; lean_object* v_snd_883_; lean_object* v_fst_884_; lean_object* v_snd_885_; size_t v___x_886_; size_t v___x_887_; uint8_t v___x_888_; 
v_data_879_ = lean_ctor_get(v_e_708_, 0);
v_expr_880_ = lean_ctor_get(v_e_708_, 1);
lean_inc_ref(v_expr_880_);
v___x_881_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_expr_880_, v_off_709_, v_a_710_, v_a_711_);
v_fst_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_fst_882_);
v_snd_883_ = lean_ctor_get(v___x_881_, 1);
lean_inc(v_snd_883_);
lean_dec_ref(v___x_881_);
v_fst_884_ = lean_ctor_get(v_fst_882_, 0);
lean_inc(v_fst_884_);
v_snd_885_ = lean_ctor_get(v_fst_882_, 1);
lean_inc(v_snd_885_);
lean_dec(v_fst_882_);
v___x_886_ = lean_ptr_addr(v_expr_880_);
v___x_887_ = lean_ptr_addr(v_fst_884_);
v___x_888_ = lean_usize_dec_eq(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
lean_inc(v_data_879_);
lean_dec_ref_known(v_e_708_, 2);
v___x_889_ = l_Lean_Expr_mdata___override(v_data_879_, v_fst_884_);
v_r_718_ = v___x_889_;
v___y_719_ = v_snd_885_;
v___y_720_ = v_snd_883_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_884_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_885_;
v___y_720_ = v_snd_883_;
goto v___jp_717_;
}
}
case 11:
{
lean_object* v_typeName_890_; lean_object* v_idx_891_; lean_object* v_struct_892_; lean_object* v___x_893_; lean_object* v_fst_894_; lean_object* v_snd_895_; lean_object* v_fst_896_; lean_object* v_snd_897_; size_t v___x_898_; size_t v___x_899_; uint8_t v___x_900_; 
v_typeName_890_ = lean_ctor_get(v_e_708_, 0);
v_idx_891_ = lean_ctor_get(v_e_708_, 1);
v_struct_892_ = lean_ctor_get(v_e_708_, 2);
lean_inc_ref(v_struct_892_);
v___x_893_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_706_, v_betaHead_707_, v_struct_892_, v_off_709_, v_a_710_, v_a_711_);
v_fst_894_ = lean_ctor_get(v___x_893_, 0);
lean_inc(v_fst_894_);
v_snd_895_ = lean_ctor_get(v___x_893_, 1);
lean_inc(v_snd_895_);
lean_dec_ref(v___x_893_);
v_fst_896_ = lean_ctor_get(v_fst_894_, 0);
lean_inc(v_fst_896_);
v_snd_897_ = lean_ctor_get(v_fst_894_, 1);
lean_inc(v_snd_897_);
lean_dec(v_fst_894_);
v___x_898_ = lean_ptr_addr(v_struct_892_);
v___x_899_ = lean_ptr_addr(v_fst_896_);
v___x_900_ = lean_usize_dec_eq(v___x_898_, v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
lean_inc(v_idx_891_);
lean_inc(v_typeName_890_);
lean_dec_ref_known(v_e_708_, 3);
v___x_901_ = l_Lean_Expr_proj___override(v_typeName_890_, v_idx_891_, v_fst_896_);
v_r_718_ = v___x_901_;
v___y_719_ = v_snd_897_;
v___y_720_ = v_snd_895_;
goto v___jp_717_;
}
else
{
lean_dec(v_fst_896_);
v_r_718_ = v_e_708_;
v___y_719_ = v_snd_897_;
v___y_720_ = v_snd_895_;
goto v___jp_717_;
}
}
default: 
{
lean_dec(v_off_709_);
v_r_718_ = v_e_708_;
v___y_719_ = v_a_710_;
v___y_720_ = v_a_711_;
goto v___jp_717_;
}
}
}
v___jp_717_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
lean_inc_ref(v_r_718_);
v___x_721_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(v___y_719_, v_key_716_, v_r_718_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v_r_718_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
v___x_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___y_720_);
return v___x_723_;
}
}
else
{
lean_object* v___x_902_; lean_object* v___x_903_; 
lean_dec(v_off_709_);
v___x_902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_902_, 0, v_e_708_);
lean_ctor_set(v___x_902_, 1, v_a_710_);
v___x_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v_a_711_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo(lean_object* v_b_904_, lean_object* v_subst_905_, uint8_t v_betaHead_906_, lean_object* v_a_907_){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v_fst_911_; lean_object* v_snd_912_; lean_object* v_fst_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_920_; 
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_obj_once(&l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1, &l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1_once, _init_l_Lean_Elab_RawTerm_instantiateRevMemo___closed__1);
v___x_910_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_905_, v_betaHead_906_, v_b_904_, v___x_908_, v___x_909_, v_a_907_);
v_fst_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_fst_911_);
v_snd_912_ = lean_ctor_get(v___x_910_, 1);
lean_inc(v_snd_912_);
lean_dec_ref(v___x_910_);
v_fst_913_ = lean_ctor_get(v_fst_911_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v_fst_911_);
if (v_isSharedCheck_920_ == 0)
{
lean_object* v_unused_921_; 
v_unused_921_ = lean_ctor_get(v_fst_911_, 1);
lean_dec(v_unused_921_);
v___x_915_ = v_fst_911_;
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_fst_913_);
lean_dec(v_fst_911_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 1, v_snd_912_);
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_fst_913_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_snd_912_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_instantiateRevMemo___boxed(lean_object* v_b_922_, lean_object* v_subst_923_, lean_object* v_betaHead_924_, lean_object* v_a_925_){
_start:
{
uint8_t v_betaHead_boxed_926_; lean_object* v_res_927_; 
v_betaHead_boxed_926_ = lean_unbox(v_betaHead_924_);
v_res_927_ = l_Lean_Elab_RawTerm_instantiateRevMemo(v_b_922_, v_subst_923_, v_betaHead_boxed_926_, v_a_925_);
lean_dec_ref(v_subst_923_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2___boxed(lean_object* v_subst_928_, lean_object* v_betaHead_929_, lean_object* v_off_930_, lean_object* v_sz_931_, lean_object* v_i_932_, lean_object* v_bs_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
uint8_t v_betaHead_boxed_936_; size_t v_sz_boxed_937_; size_t v_i_boxed_938_; lean_object* v_res_939_; 
v_betaHead_boxed_936_ = lean_unbox(v_betaHead_929_);
v_sz_boxed_937_ = lean_unbox_usize(v_sz_931_);
lean_dec(v_sz_931_);
v_i_boxed_938_ = lean_unbox_usize(v_i_932_);
lean_dec(v_i_932_);
v_res_939_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__2(v_subst_928_, v_betaHead_boxed_936_, v_off_930_, v_sz_boxed_937_, v_i_boxed_938_, v_bs_933_, v___y_934_, v___y_935_);
lean_dec_ref(v_subst_928_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go___boxed(lean_object* v_subst_940_, lean_object* v_betaHead_941_, lean_object* v_e_942_, lean_object* v_off_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
uint8_t v_betaHead_boxed_946_; lean_object* v_res_947_; 
v_betaHead_boxed_946_ = lean_unbox(v_betaHead_941_);
v_res_947_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go(v_subst_940_, v_betaHead_boxed_946_, v_e_942_, v_off_943_, v_a_944_, v_a_945_);
lean_dec_ref(v_subst_940_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0(lean_object* v_00_u03b2_948_, lean_object* v_m_949_, lean_object* v_a_950_, lean_object* v_b_951_){
_start:
{
lean_object* v___x_952_; 
v___x_952_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0___redArg(v_m_949_, v_a_950_, v_b_951_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1(lean_object* v_00_u03b2_953_, lean_object* v_m_954_, lean_object* v_a_955_){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___redArg(v_m_954_, v_a_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1___boxed(lean_object* v_00_u03b2_957_, lean_object* v_m_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1(v_00_u03b2_957_, v_m_958_, v_a_959_);
lean_dec_ref(v_a_959_);
lean_dec_ref(v_m_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5(lean_object* v___x_961_, lean_object* v_inst_962_, lean_object* v_a_963_, lean_object* v___y_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___redArg(v___x_961_, v_a_963_, v___y_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5___boxed(lean_object* v___x_966_, lean_object* v_inst_967_, lean_object* v_a_968_, lean_object* v___y_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_betaMemo_spec__5(v___x_966_, v_inst_967_, v_a_968_, v___y_969_);
lean_dec(v___x_966_);
return v_res_970_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1(lean_object* v_00_u03b2_971_, lean_object* v_a_972_, lean_object* v_x_973_){
_start:
{
uint8_t v___x_974_; 
v___x_974_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___redArg(v_a_972_, v_x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1___boxed(lean_object* v_00_u03b2_975_, lean_object* v_a_976_, lean_object* v_x_977_){
_start:
{
uint8_t v_res_978_; lean_object* v_r_979_; 
v_res_978_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__1(v_00_u03b2_975_, v_a_976_, v_x_977_);
lean_dec(v_x_977_);
lean_dec_ref(v_a_976_);
v_r_979_ = lean_box(v_res_978_);
return v_r_979_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2(lean_object* v_00_u03b2_980_, lean_object* v_data_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2___redArg(v_data_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3(lean_object* v_00_u03b2_983_, lean_object* v_a_984_, lean_object* v_b_985_, lean_object* v_x_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__3___redArg(v_a_984_, v_b_985_, v_x_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5(lean_object* v_00_u03b2_988_, lean_object* v_a_989_, lean_object* v_x_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___redArg(v_a_989_, v_x_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5___boxed(lean_object* v_00_u03b2_992_, lean_object* v_a_993_, lean_object* v_x_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__1_spec__5(v_00_u03b2_992_, v_a_993_, v_x_994_);
lean_dec(v_x_994_);
lean_dec_ref(v_a_993_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_996_, lean_object* v_i_997_, lean_object* v_source_998_, lean_object* v_target_999_){
_start:
{
lean_object* v___x_1000_; 
v___x_1000_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4___redArg(v_i_997_, v_source_998_, v_target_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9(lean_object* v_00_u03b2_1001_, lean_object* v_x_1002_, lean_object* v_x_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_instantiateRevMemo_go_spec__0_spec__2_spec__4_spec__9___redArg(v_x_1002_, v_x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(size_t v_a_1005_, lean_object* v_x_1006_){
_start:
{
if (lean_obj_tag(v_x_1006_) == 0)
{
lean_object* v___x_1007_; 
v___x_1007_ = lean_box(0);
return v___x_1007_;
}
else
{
lean_object* v_key_1008_; lean_object* v_value_1009_; lean_object* v_tail_1010_; size_t v___x_1011_; uint8_t v___x_1012_; 
v_key_1008_ = lean_ctor_get(v_x_1006_, 0);
v_value_1009_ = lean_ctor_get(v_x_1006_, 1);
v_tail_1010_ = lean_ctor_get(v_x_1006_, 2);
v___x_1011_ = lean_unbox_usize(v_key_1008_);
v___x_1012_ = lean_usize_dec_eq(v___x_1011_, v_a_1005_);
if (v___x_1012_ == 0)
{
v_x_1006_ = v_tail_1010_;
goto _start;
}
else
{
lean_object* v___x_1014_; 
lean_inc(v_value_1009_);
v___x_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1014_, 0, v_value_1009_);
return v___x_1014_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg___boxed(lean_object* v_a_1015_, lean_object* v_x_1016_){
_start:
{
size_t v_a_boxed_1017_; lean_object* v_res_1018_; 
v_a_boxed_1017_ = lean_unbox_usize(v_a_1015_);
lean_dec(v_a_1015_);
v_res_1018_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_boxed_1017_, v_x_1016_);
lean_dec(v_x_1016_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(lean_object* v_m_1019_, size_t v_a_1020_){
_start:
{
lean_object* v_buckets_1021_; lean_object* v___x_1022_; uint64_t v___x_1023_; uint64_t v___x_1024_; uint64_t v___x_1025_; uint64_t v_fold_1026_; uint64_t v___x_1027_; uint64_t v___x_1028_; uint64_t v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; size_t v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v_buckets_1021_ = lean_ctor_get(v_m_1019_, 1);
v___x_1022_ = lean_array_get_size(v_buckets_1021_);
v___x_1023_ = lean_usize_to_uint64(v_a_1020_);
v___x_1024_ = 32ULL;
v___x_1025_ = lean_uint64_shift_right(v___x_1023_, v___x_1024_);
v_fold_1026_ = lean_uint64_xor(v___x_1023_, v___x_1025_);
v___x_1027_ = 16ULL;
v___x_1028_ = lean_uint64_shift_right(v_fold_1026_, v___x_1027_);
v___x_1029_ = lean_uint64_xor(v_fold_1026_, v___x_1028_);
v___x_1030_ = lean_uint64_to_usize(v___x_1029_);
v___x_1031_ = lean_usize_of_nat(v___x_1022_);
v___x_1032_ = ((size_t)1ULL);
v___x_1033_ = lean_usize_sub(v___x_1031_, v___x_1032_);
v___x_1034_ = lean_usize_land(v___x_1030_, v___x_1033_);
v___x_1035_ = lean_array_uget_borrowed(v_buckets_1021_, v___x_1034_);
v___x_1036_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_1020_, v___x_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg___boxed(lean_object* v_m_1037_, lean_object* v_a_1038_){
_start:
{
size_t v_a_boxed_1039_; lean_object* v_res_1040_; 
v_a_boxed_1039_ = lean_unbox_usize(v_a_1038_);
lean_dec(v_a_1038_);
v_res_1040_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_m_1037_, v_a_boxed_1039_);
lean_dec_ref(v_m_1037_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(size_t v_a_1041_, lean_object* v_b_1042_, lean_object* v_x_1043_){
_start:
{
if (lean_obj_tag(v_x_1043_) == 0)
{
lean_dec(v_b_1042_);
return v_x_1043_;
}
else
{
lean_object* v_key_1044_; lean_object* v_value_1045_; lean_object* v_tail_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1060_; 
v_key_1044_ = lean_ctor_get(v_x_1043_, 0);
v_value_1045_ = lean_ctor_get(v_x_1043_, 1);
v_tail_1046_ = lean_ctor_get(v_x_1043_, 2);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_x_1043_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1048_ = v_x_1043_;
v_isShared_1049_ = v_isSharedCheck_1060_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_tail_1046_);
lean_inc(v_value_1045_);
lean_inc(v_key_1044_);
lean_dec(v_x_1043_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1060_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
size_t v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = lean_unbox_usize(v_key_1044_);
v___x_1051_ = lean_usize_dec_eq(v___x_1050_, v_a_1041_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1054_; 
v___x_1052_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1041_, v_b_1042_, v_tail_1046_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 2, v___x_1052_);
v___x_1054_ = v___x_1048_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_key_1044_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_value_1045_);
lean_ctor_set(v_reuseFailAlloc_1055_, 2, v___x_1052_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
else
{
lean_object* v___x_1056_; lean_object* v___x_1058_; 
lean_dec(v_value_1045_);
lean_dec(v_key_1044_);
v___x_1056_ = lean_box_usize(v_a_1041_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v_b_1042_);
lean_ctor_set(v___x_1048_, 0, v___x_1056_);
v___x_1058_ = v___x_1048_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_b_1042_);
lean_ctor_set(v_reuseFailAlloc_1059_, 2, v_tail_1046_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg___boxed(lean_object* v_a_1061_, lean_object* v_b_1062_, lean_object* v_x_1063_){
_start:
{
size_t v_a_boxed_1064_; lean_object* v_res_1065_; 
v_a_boxed_1064_ = lean_unbox_usize(v_a_1061_);
lean_dec(v_a_1061_);
v_res_1065_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_boxed_1064_, v_b_1062_, v_x_1063_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_1066_, lean_object* v_x_1067_){
_start:
{
if (lean_obj_tag(v_x_1067_) == 0)
{
return v_x_1066_;
}
else
{
lean_object* v_key_1068_; lean_object* v_value_1069_; lean_object* v_tail_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1094_; 
v_key_1068_ = lean_ctor_get(v_x_1067_, 0);
v_value_1069_ = lean_ctor_get(v_x_1067_, 1);
v_tail_1070_ = lean_ctor_get(v_x_1067_, 2);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_x_1067_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1072_ = v_x_1067_;
v_isShared_1073_ = v_isSharedCheck_1094_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_tail_1070_);
lean_inc(v_value_1069_);
lean_inc(v_key_1068_);
lean_dec(v_x_1067_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1094_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1074_; size_t v___x_1075_; uint64_t v___x_1076_; uint64_t v___x_1077_; uint64_t v___x_1078_; uint64_t v_fold_1079_; uint64_t v___x_1080_; uint64_t v___x_1081_; uint64_t v___x_1082_; size_t v___x_1083_; size_t v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; size_t v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1090_; 
v___x_1074_ = lean_array_get_size(v_x_1066_);
v___x_1075_ = lean_unbox_usize(v_key_1068_);
v___x_1076_ = lean_usize_to_uint64(v___x_1075_);
v___x_1077_ = 32ULL;
v___x_1078_ = lean_uint64_shift_right(v___x_1076_, v___x_1077_);
v_fold_1079_ = lean_uint64_xor(v___x_1076_, v___x_1078_);
v___x_1080_ = 16ULL;
v___x_1081_ = lean_uint64_shift_right(v_fold_1079_, v___x_1080_);
v___x_1082_ = lean_uint64_xor(v_fold_1079_, v___x_1081_);
v___x_1083_ = lean_uint64_to_usize(v___x_1082_);
v___x_1084_ = lean_usize_of_nat(v___x_1074_);
v___x_1085_ = ((size_t)1ULL);
v___x_1086_ = lean_usize_sub(v___x_1084_, v___x_1085_);
v___x_1087_ = lean_usize_land(v___x_1083_, v___x_1086_);
v___x_1088_ = lean_array_uget_borrowed(v_x_1066_, v___x_1087_);
lean_inc(v___x_1088_);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 2, v___x_1088_);
v___x_1090_ = v___x_1072_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_key_1068_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v_value_1069_);
lean_ctor_set(v_reuseFailAlloc_1093_, 2, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_array_uset(v_x_1066_, v___x_1087_, v___x_1090_);
v_x_1066_ = v___x_1091_;
v_x_1067_ = v_tail_1070_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1095_, lean_object* v_source_1096_, lean_object* v_target_1097_){
_start:
{
lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = lean_array_get_size(v_source_1096_);
v___x_1099_ = lean_nat_dec_lt(v_i_1095_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_dec_ref(v_source_1096_);
lean_dec(v_i_1095_);
return v_target_1097_;
}
else
{
lean_object* v_es_1100_; lean_object* v___x_1101_; lean_object* v_source_1102_; lean_object* v_target_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v_es_1100_ = lean_array_fget(v_source_1096_, v_i_1095_);
v___x_1101_ = lean_box(0);
v_source_1102_ = lean_array_fset(v_source_1096_, v_i_1095_, v___x_1101_);
v_target_1103_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1097_, v_es_1100_);
v___x_1104_ = lean_unsigned_to_nat(1u);
v___x_1105_ = lean_nat_add(v_i_1095_, v___x_1104_);
lean_dec(v_i_1095_);
v_i_1095_ = v___x_1105_;
v_source_1096_ = v_source_1102_;
v_target_1097_ = v_target_1103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(lean_object* v_data_1107_){
_start:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v_nbuckets_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1108_ = lean_array_get_size(v_data_1107_);
v___x_1109_ = lean_unsigned_to_nat(2u);
v_nbuckets_1110_ = lean_nat_mul(v___x_1108_, v___x_1109_);
v___x_1111_ = lean_unsigned_to_nat(0u);
v___x_1112_ = lean_box(0);
v___x_1113_ = lean_mk_array(v_nbuckets_1110_, v___x_1112_);
v___x_1114_ = lean_array_propagate_mark(v_data_1107_, v___x_1113_);
v___x_1115_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(v___x_1111_, v_data_1107_, v___x_1114_);
return v___x_1115_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(size_t v_a_1116_, lean_object* v_x_1117_){
_start:
{
if (lean_obj_tag(v_x_1117_) == 0)
{
uint8_t v___x_1118_; 
v___x_1118_ = 0;
return v___x_1118_;
}
else
{
lean_object* v_key_1119_; lean_object* v_tail_1120_; size_t v___x_1121_; uint8_t v___x_1122_; 
v_key_1119_ = lean_ctor_get(v_x_1117_, 0);
v_tail_1120_ = lean_ctor_get(v_x_1117_, 2);
v___x_1121_ = lean_unbox_usize(v_key_1119_);
v___x_1122_ = lean_usize_dec_eq(v___x_1121_, v_a_1116_);
if (v___x_1122_ == 0)
{
v_x_1117_ = v_tail_1120_;
goto _start;
}
else
{
return v___x_1122_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_1124_, lean_object* v_x_1125_){
_start:
{
size_t v_a_boxed_1126_; uint8_t v_res_1127_; lean_object* v_r_1128_; 
v_a_boxed_1126_ = lean_unbox_usize(v_a_1124_);
lean_dec(v_a_1124_);
v_res_1127_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_boxed_1126_, v_x_1125_);
lean_dec(v_x_1125_);
v_r_1128_ = lean_box(v_res_1127_);
return v_r_1128_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(lean_object* v_m_1129_, size_t v_a_1130_, lean_object* v_b_1131_){
_start:
{
lean_object* v_size_1132_; lean_object* v_buckets_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1177_; 
v_size_1132_ = lean_ctor_get(v_m_1129_, 0);
v_buckets_1133_ = lean_ctor_get(v_m_1129_, 1);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_m_1129_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1135_ = v_m_1129_;
v_isShared_1136_ = v_isSharedCheck_1177_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_buckets_1133_);
lean_inc(v_size_1132_);
lean_dec(v_m_1129_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1177_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1137_; uint64_t v___x_1138_; uint64_t v___x_1139_; uint64_t v___x_1140_; uint64_t v_fold_1141_; uint64_t v___x_1142_; uint64_t v___x_1143_; uint64_t v___x_1144_; size_t v___x_1145_; size_t v___x_1146_; size_t v___x_1147_; size_t v___x_1148_; size_t v___x_1149_; lean_object* v_bkt_1150_; uint8_t v___x_1151_; 
v___x_1137_ = lean_array_get_size(v_buckets_1133_);
v___x_1138_ = lean_usize_to_uint64(v_a_1130_);
v___x_1139_ = 32ULL;
v___x_1140_ = lean_uint64_shift_right(v___x_1138_, v___x_1139_);
v_fold_1141_ = lean_uint64_xor(v___x_1138_, v___x_1140_);
v___x_1142_ = 16ULL;
v___x_1143_ = lean_uint64_shift_right(v_fold_1141_, v___x_1142_);
v___x_1144_ = lean_uint64_xor(v_fold_1141_, v___x_1143_);
v___x_1145_ = lean_uint64_to_usize(v___x_1144_);
v___x_1146_ = lean_usize_of_nat(v___x_1137_);
v___x_1147_ = ((size_t)1ULL);
v___x_1148_ = lean_usize_sub(v___x_1146_, v___x_1147_);
v___x_1149_ = lean_usize_land(v___x_1145_, v___x_1148_);
v_bkt_1150_ = lean_array_uget_borrowed(v_buckets_1133_, v___x_1149_);
v___x_1151_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_1130_, v_bkt_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v_size_x27_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v_buckets_x27_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; uint8_t v___x_1162_; 
v___x_1152_ = lean_unsigned_to_nat(1u);
v_size_x27_1153_ = lean_nat_add(v_size_1132_, v___x_1152_);
lean_dec(v_size_1132_);
v___x_1154_ = lean_box_usize(v_a_1130_);
lean_inc(v_bkt_1150_);
v___x_1155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v_b_1131_);
lean_ctor_set(v___x_1155_, 2, v_bkt_1150_);
v_buckets_x27_1156_ = lean_array_uset(v_buckets_1133_, v___x_1149_, v___x_1155_);
v___x_1157_ = lean_unsigned_to_nat(4u);
v___x_1158_ = lean_nat_mul(v_size_x27_1153_, v___x_1157_);
v___x_1159_ = lean_unsigned_to_nat(3u);
v___x_1160_ = lean_nat_div(v___x_1158_, v___x_1159_);
lean_dec(v___x_1158_);
v___x_1161_ = lean_array_get_size(v_buckets_x27_1156_);
v___x_1162_ = lean_nat_dec_le(v___x_1160_, v___x_1161_);
lean_dec(v___x_1160_);
if (v___x_1162_ == 0)
{
lean_object* v_val_1163_; lean_object* v___x_1165_; 
v_val_1163_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(v_buckets_x27_1156_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v_val_1163_);
lean_ctor_set(v___x_1135_, 0, v_size_x27_1153_);
v___x_1165_ = v___x_1135_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_size_x27_1153_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_val_1163_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
else
{
lean_object* v___x_1168_; 
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v_buckets_x27_1156_);
lean_ctor_set(v___x_1135_, 0, v_size_x27_1153_);
v___x_1168_ = v___x_1135_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_size_x27_1153_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_buckets_x27_1156_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
}
else
{
lean_object* v___x_1170_; lean_object* v_buckets_x27_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1175_; 
lean_inc(v_bkt_1150_);
v___x_1170_ = lean_box(0);
v_buckets_x27_1171_ = lean_array_uset(v_buckets_1133_, v___x_1149_, v___x_1170_);
v___x_1172_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1130_, v_b_1131_, v_bkt_1150_);
v___x_1173_ = lean_array_uset(v_buckets_x27_1171_, v___x_1149_, v___x_1172_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___x_1173_);
v___x_1175_ = v___x_1135_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_size_1132_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v___x_1173_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg___boxed(lean_object* v_m_1178_, lean_object* v_a_1179_, lean_object* v_b_1180_){
_start:
{
size_t v_a_boxed_1181_; lean_object* v_res_1182_; 
v_a_boxed_1181_ = lean_unbox_usize(v_a_1179_);
lean_dec(v_a_1179_);
v_res_1182_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v_m_1178_, v_a_boxed_1181_, v_b_1180_);
return v_res_1182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(lean_object* v_e_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v_r_1186_; lean_object* v___y_1187_; size_t v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_ptr_addr(v_e_1183_);
v___x_1192_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_a_1184_, v___x_1191_);
if (lean_obj_tag(v___x_1192_) == 1)
{
lean_object* v_val_1193_; lean_object* v___x_1194_; 
lean_dec_ref(v_e_1183_);
v_val_1193_ = lean_ctor_get(v___x_1192_, 0);
lean_inc(v_val_1193_);
lean_dec_ref_known(v___x_1192_, 1);
v___x_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1194_, 0, v_val_1193_);
lean_ctor_set(v___x_1194_, 1, v_a_1184_);
return v___x_1194_;
}
else
{
lean_dec(v___x_1192_);
switch(lean_obj_tag(v_e_1183_))
{
case 10:
{
lean_object* v_expr_1195_; lean_object* v___x_1196_; lean_object* v_fst_1197_; lean_object* v_snd_1198_; 
v_expr_1195_ = lean_ctor_get(v_e_1183_, 1);
lean_inc_ref(v_expr_1195_);
v___x_1196_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_expr_1195_, v_a_1184_);
v_fst_1197_ = lean_ctor_get(v___x_1196_, 0);
lean_inc(v_fst_1197_);
v_snd_1198_ = lean_ctor_get(v___x_1196_, 1);
lean_inc(v_snd_1198_);
lean_dec_ref(v___x_1196_);
v_r_1186_ = v_fst_1197_;
v___y_1187_ = v_snd_1198_;
goto v___jp_1185_;
}
case 5:
{
lean_object* v_fn_1199_; lean_object* v_arg_1200_; lean_object* v___x_1201_; lean_object* v_fst_1202_; lean_object* v_snd_1203_; lean_object* v___x_1204_; lean_object* v_fst_1205_; lean_object* v_snd_1206_; size_t v___x_1207_; size_t v___x_1208_; uint8_t v___x_1209_; 
v_fn_1199_ = lean_ctor_get(v_e_1183_, 0);
v_arg_1200_ = lean_ctor_get(v_e_1183_, 1);
lean_inc_ref(v_fn_1199_);
v___x_1201_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_fn_1199_, v_a_1184_);
v_fst_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_fst_1202_);
v_snd_1203_ = lean_ctor_get(v___x_1201_, 1);
lean_inc(v_snd_1203_);
lean_dec_ref(v___x_1201_);
lean_inc_ref(v_arg_1200_);
v___x_1204_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_arg_1200_, v_snd_1203_);
v_fst_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_fst_1205_);
v_snd_1206_ = lean_ctor_get(v___x_1204_, 1);
lean_inc(v_snd_1206_);
lean_dec_ref(v___x_1204_);
v___x_1207_ = lean_ptr_addr(v_fn_1199_);
v___x_1208_ = lean_ptr_addr(v_fst_1202_);
v___x_1209_ = lean_usize_dec_eq(v___x_1207_, v___x_1208_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_Expr_app___override(v_fst_1202_, v_fst_1205_);
v_r_1186_ = v___x_1210_;
v___y_1187_ = v_snd_1206_;
goto v___jp_1185_;
}
else
{
size_t v___x_1211_; size_t v___x_1212_; uint8_t v___x_1213_; 
v___x_1211_ = lean_ptr_addr(v_arg_1200_);
v___x_1212_ = lean_ptr_addr(v_fst_1205_);
v___x_1213_ = lean_usize_dec_eq(v___x_1211_, v___x_1212_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; 
v___x_1214_ = l_Lean_Expr_app___override(v_fst_1202_, v_fst_1205_);
v_r_1186_ = v___x_1214_;
v___y_1187_ = v_snd_1206_;
goto v___jp_1185_;
}
else
{
lean_dec(v_fst_1205_);
lean_dec(v_fst_1202_);
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_snd_1206_;
goto v___jp_1185_;
}
}
}
case 6:
{
lean_object* v_binderName_1215_; lean_object* v_binderType_1216_; lean_object* v_body_1217_; uint8_t v_binderInfo_1218_; lean_object* v___x_1219_; lean_object* v_fst_1220_; lean_object* v_snd_1221_; lean_object* v___x_1222_; lean_object* v_fst_1223_; lean_object* v_snd_1224_; size_t v___x_1225_; size_t v___x_1226_; uint8_t v___x_1227_; 
v_binderName_1215_ = lean_ctor_get(v_e_1183_, 0);
v_binderType_1216_ = lean_ctor_get(v_e_1183_, 1);
v_body_1217_ = lean_ctor_get(v_e_1183_, 2);
v_binderInfo_1218_ = lean_ctor_get_uint8(v_e_1183_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1216_);
v___x_1219_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_binderType_1216_, v_a_1184_);
v_fst_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_fst_1220_);
v_snd_1221_ = lean_ctor_get(v___x_1219_, 1);
lean_inc(v_snd_1221_);
lean_dec_ref(v___x_1219_);
lean_inc_ref(v_body_1217_);
v___x_1222_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1217_, v_snd_1221_);
v_fst_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_fst_1223_);
v_snd_1224_ = lean_ctor_get(v___x_1222_, 1);
lean_inc(v_snd_1224_);
lean_dec_ref(v___x_1222_);
v___x_1225_ = lean_ptr_addr(v_binderType_1216_);
v___x_1226_ = lean_ptr_addr(v_fst_1220_);
v___x_1227_ = lean_usize_dec_eq(v___x_1225_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; 
lean_inc(v_binderName_1215_);
v___x_1228_ = l_Lean_Expr_lam___override(v_binderName_1215_, v_fst_1220_, v_fst_1223_, v_binderInfo_1218_);
v_r_1186_ = v___x_1228_;
v___y_1187_ = v_snd_1224_;
goto v___jp_1185_;
}
else
{
size_t v___x_1229_; size_t v___x_1230_; uint8_t v___x_1231_; 
v___x_1229_ = lean_ptr_addr(v_body_1217_);
v___x_1230_ = lean_ptr_addr(v_fst_1223_);
v___x_1231_ = lean_usize_dec_eq(v___x_1229_, v___x_1230_);
if (v___x_1231_ == 0)
{
lean_object* v___x_1232_; 
lean_inc(v_binderName_1215_);
v___x_1232_ = l_Lean_Expr_lam___override(v_binderName_1215_, v_fst_1220_, v_fst_1223_, v_binderInfo_1218_);
v_r_1186_ = v___x_1232_;
v___y_1187_ = v_snd_1224_;
goto v___jp_1185_;
}
else
{
uint8_t v___x_1233_; 
v___x_1233_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1218_, v_binderInfo_1218_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; 
lean_inc(v_binderName_1215_);
v___x_1234_ = l_Lean_Expr_lam___override(v_binderName_1215_, v_fst_1220_, v_fst_1223_, v_binderInfo_1218_);
v_r_1186_ = v___x_1234_;
v___y_1187_ = v_snd_1224_;
goto v___jp_1185_;
}
else
{
lean_dec(v_fst_1223_);
lean_dec(v_fst_1220_);
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_snd_1224_;
goto v___jp_1185_;
}
}
}
}
case 7:
{
lean_object* v_binderName_1235_; lean_object* v_binderType_1236_; lean_object* v_body_1237_; uint8_t v_binderInfo_1238_; lean_object* v___x_1239_; lean_object* v_fst_1240_; lean_object* v_snd_1241_; lean_object* v___x_1242_; lean_object* v_fst_1243_; lean_object* v_snd_1244_; size_t v___x_1245_; size_t v___x_1246_; uint8_t v___x_1247_; 
v_binderName_1235_ = lean_ctor_get(v_e_1183_, 0);
v_binderType_1236_ = lean_ctor_get(v_e_1183_, 1);
v_body_1237_ = lean_ctor_get(v_e_1183_, 2);
v_binderInfo_1238_ = lean_ctor_get_uint8(v_e_1183_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1236_);
v___x_1239_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_binderType_1236_, v_a_1184_);
v_fst_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_fst_1240_);
v_snd_1241_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_snd_1241_);
lean_dec_ref(v___x_1239_);
lean_inc_ref(v_body_1237_);
v___x_1242_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1237_, v_snd_1241_);
v_fst_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_fst_1243_);
v_snd_1244_ = lean_ctor_get(v___x_1242_, 1);
lean_inc(v_snd_1244_);
lean_dec_ref(v___x_1242_);
v___x_1245_ = lean_ptr_addr(v_binderType_1236_);
v___x_1246_ = lean_ptr_addr(v_fst_1240_);
v___x_1247_ = lean_usize_dec_eq(v___x_1245_, v___x_1246_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; 
lean_inc(v_binderName_1235_);
v___x_1248_ = l_Lean_Expr_forallE___override(v_binderName_1235_, v_fst_1240_, v_fst_1243_, v_binderInfo_1238_);
v_r_1186_ = v___x_1248_;
v___y_1187_ = v_snd_1244_;
goto v___jp_1185_;
}
else
{
size_t v___x_1249_; size_t v___x_1250_; uint8_t v___x_1251_; 
v___x_1249_ = lean_ptr_addr(v_body_1237_);
v___x_1250_ = lean_ptr_addr(v_fst_1243_);
v___x_1251_ = lean_usize_dec_eq(v___x_1249_, v___x_1250_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; 
lean_inc(v_binderName_1235_);
v___x_1252_ = l_Lean_Expr_forallE___override(v_binderName_1235_, v_fst_1240_, v_fst_1243_, v_binderInfo_1238_);
v_r_1186_ = v___x_1252_;
v___y_1187_ = v_snd_1244_;
goto v___jp_1185_;
}
else
{
uint8_t v___x_1253_; 
v___x_1253_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1238_, v_binderInfo_1238_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
lean_inc(v_binderName_1235_);
v___x_1254_ = l_Lean_Expr_forallE___override(v_binderName_1235_, v_fst_1240_, v_fst_1243_, v_binderInfo_1238_);
v_r_1186_ = v___x_1254_;
v___y_1187_ = v_snd_1244_;
goto v___jp_1185_;
}
else
{
lean_dec(v_fst_1243_);
lean_dec(v_fst_1240_);
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_snd_1244_;
goto v___jp_1185_;
}
}
}
}
case 8:
{
lean_object* v_declName_1255_; lean_object* v_type_1256_; lean_object* v_value_1257_; lean_object* v_body_1258_; uint8_t v_nondep_1259_; lean_object* v___x_1260_; lean_object* v_fst_1261_; lean_object* v_snd_1262_; lean_object* v___x_1263_; lean_object* v_fst_1264_; lean_object* v_snd_1265_; lean_object* v___x_1266_; lean_object* v_fst_1267_; lean_object* v_snd_1268_; size_t v___x_1269_; size_t v___x_1270_; uint8_t v___x_1271_; 
v_declName_1255_ = lean_ctor_get(v_e_1183_, 0);
v_type_1256_ = lean_ctor_get(v_e_1183_, 1);
v_value_1257_ = lean_ctor_get(v_e_1183_, 2);
v_body_1258_ = lean_ctor_get(v_e_1183_, 3);
v_nondep_1259_ = lean_ctor_get_uint8(v_e_1183_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1256_);
v___x_1260_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_type_1256_, v_a_1184_);
v_fst_1261_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_fst_1261_);
v_snd_1262_ = lean_ctor_get(v___x_1260_, 1);
lean_inc(v_snd_1262_);
lean_dec_ref(v___x_1260_);
lean_inc_ref(v_value_1257_);
v___x_1263_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_value_1257_, v_snd_1262_);
v_fst_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_fst_1264_);
v_snd_1265_ = lean_ctor_get(v___x_1263_, 1);
lean_inc(v_snd_1265_);
lean_dec_ref(v___x_1263_);
lean_inc_ref(v_body_1258_);
v___x_1266_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_body_1258_, v_snd_1265_);
v_fst_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_fst_1267_);
v_snd_1268_ = lean_ctor_get(v___x_1266_, 1);
lean_inc(v_snd_1268_);
lean_dec_ref(v___x_1266_);
v___x_1269_ = lean_ptr_addr(v_type_1256_);
v___x_1270_ = lean_ptr_addr(v_fst_1261_);
v___x_1271_ = lean_usize_dec_eq(v___x_1269_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; 
lean_inc(v_declName_1255_);
v___x_1272_ = l_Lean_Expr_letE___override(v_declName_1255_, v_fst_1261_, v_fst_1264_, v_fst_1267_, v_nondep_1259_);
v_r_1186_ = v___x_1272_;
v___y_1187_ = v_snd_1268_;
goto v___jp_1185_;
}
else
{
size_t v___x_1273_; size_t v___x_1274_; uint8_t v___x_1275_; 
v___x_1273_ = lean_ptr_addr(v_value_1257_);
v___x_1274_ = lean_ptr_addr(v_fst_1264_);
v___x_1275_ = lean_usize_dec_eq(v___x_1273_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; 
lean_inc(v_declName_1255_);
v___x_1276_ = l_Lean_Expr_letE___override(v_declName_1255_, v_fst_1261_, v_fst_1264_, v_fst_1267_, v_nondep_1259_);
v_r_1186_ = v___x_1276_;
v___y_1187_ = v_snd_1268_;
goto v___jp_1185_;
}
else
{
size_t v___x_1277_; size_t v___x_1278_; uint8_t v___x_1279_; 
v___x_1277_ = lean_ptr_addr(v_body_1258_);
v___x_1278_ = lean_ptr_addr(v_fst_1267_);
v___x_1279_ = lean_usize_dec_eq(v___x_1277_, v___x_1278_);
if (v___x_1279_ == 0)
{
lean_object* v___x_1280_; 
lean_inc(v_declName_1255_);
v___x_1280_ = l_Lean_Expr_letE___override(v_declName_1255_, v_fst_1261_, v_fst_1264_, v_fst_1267_, v_nondep_1259_);
v_r_1186_ = v___x_1280_;
v___y_1187_ = v_snd_1268_;
goto v___jp_1185_;
}
else
{
lean_dec(v_fst_1267_);
lean_dec(v_fst_1264_);
lean_dec(v_fst_1261_);
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_snd_1268_;
goto v___jp_1185_;
}
}
}
}
case 11:
{
lean_object* v_typeName_1281_; lean_object* v_idx_1282_; lean_object* v_struct_1283_; lean_object* v___x_1284_; lean_object* v_fst_1285_; lean_object* v_snd_1286_; size_t v___x_1287_; size_t v___x_1288_; uint8_t v___x_1289_; 
v_typeName_1281_ = lean_ctor_get(v_e_1183_, 0);
v_idx_1282_ = lean_ctor_get(v_e_1183_, 1);
v_struct_1283_ = lean_ctor_get(v_e_1183_, 2);
lean_inc_ref(v_struct_1283_);
v___x_1284_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_struct_1283_, v_a_1184_);
v_fst_1285_ = lean_ctor_get(v___x_1284_, 0);
lean_inc(v_fst_1285_);
v_snd_1286_ = lean_ctor_get(v___x_1284_, 1);
lean_inc(v_snd_1286_);
lean_dec_ref(v___x_1284_);
v___x_1287_ = lean_ptr_addr(v_struct_1283_);
v___x_1288_ = lean_ptr_addr(v_fst_1285_);
v___x_1289_ = lean_usize_dec_eq(v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; 
lean_inc(v_idx_1282_);
lean_inc(v_typeName_1281_);
v___x_1290_ = l_Lean_Expr_proj___override(v_typeName_1281_, v_idx_1282_, v_fst_1285_);
v_r_1186_ = v___x_1290_;
v___y_1187_ = v_snd_1286_;
goto v___jp_1185_;
}
else
{
lean_dec(v_fst_1285_);
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_snd_1286_;
goto v___jp_1185_;
}
}
default: 
{
lean_inc_ref(v_e_1183_);
v_r_1186_ = v_e_1183_;
v___y_1187_ = v_a_1184_;
goto v___jp_1185_;
}
}
}
v___jp_1185_:
{
size_t v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1188_ = lean_ptr_addr(v_e_1183_);
lean_dec_ref(v_e_1183_);
lean_inc_ref(v_r_1186_);
v___x_1189_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v___y_1187_, v___x_1188_, v_r_1186_);
v___x_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1190_, 0, v_r_1186_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
return v___x_1190_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0(lean_object* v_00_u03b2_1291_, lean_object* v_m_1292_, size_t v_a_1293_, lean_object* v_b_1294_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___redArg(v_m_1292_, v_a_1293_, v_b_1294_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0___boxed(lean_object* v_00_u03b2_1296_, lean_object* v_m_1297_, lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
size_t v_a_boxed_1300_; lean_object* v_res_1301_; 
v_a_boxed_1300_ = lean_unbox_usize(v_a_1298_);
lean_dec(v_a_1298_);
v_res_1301_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0(v_00_u03b2_1296_, v_m_1297_, v_a_boxed_1300_, v_b_1299_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1(lean_object* v_00_u03b2_1302_, lean_object* v_m_1303_, size_t v_a_1304_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___redArg(v_m_1303_, v_a_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1___boxed(lean_object* v_00_u03b2_1306_, lean_object* v_m_1307_, lean_object* v_a_1308_){
_start:
{
size_t v_a_boxed_1309_; lean_object* v_res_1310_; 
v_a_boxed_1309_ = lean_unbox_usize(v_a_1308_);
lean_dec(v_a_1308_);
v_res_1310_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1(v_00_u03b2_1306_, v_m_1307_, v_a_boxed_1309_);
lean_dec_ref(v_m_1307_);
return v_res_1310_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0(lean_object* v_00_u03b2_1311_, size_t v_a_1312_, lean_object* v_x_1313_){
_start:
{
uint8_t v___x_1314_; 
v___x_1314_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___redArg(v_a_1312_, v_x_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1315_, lean_object* v_a_1316_, lean_object* v_x_1317_){
_start:
{
size_t v_a_boxed_1318_; uint8_t v_res_1319_; lean_object* v_r_1320_; 
v_a_boxed_1318_ = lean_unbox_usize(v_a_1316_);
lean_dec(v_a_1316_);
v_res_1319_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__0(v_00_u03b2_1315_, v_a_boxed_1318_, v_x_1317_);
lean_dec(v_x_1317_);
v_r_1320_ = lean_box(v_res_1319_);
return v_r_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1(lean_object* v_00_u03b2_1321_, lean_object* v_data_1322_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1___redArg(v_data_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2(lean_object* v_00_u03b2_1324_, size_t v_a_1325_, lean_object* v_b_1326_, lean_object* v_x_1327_){
_start:
{
lean_object* v___x_1328_; 
v___x_1328_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___redArg(v_a_1325_, v_b_1326_, v_x_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1329_, lean_object* v_a_1330_, lean_object* v_b_1331_, lean_object* v_x_1332_){
_start:
{
size_t v_a_boxed_1333_; lean_object* v_res_1334_; 
v_a_boxed_1333_ = lean_unbox_usize(v_a_1330_);
lean_dec(v_a_1330_);
v_res_1334_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__2(v_00_u03b2_1329_, v_a_boxed_1333_, v_b_1331_, v_x_1332_);
return v_res_1334_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4(lean_object* v_00_u03b2_1335_, size_t v_a_1336_, lean_object* v_x_1337_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___redArg(v_a_1336_, v_x_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1339_, lean_object* v_a_1340_, lean_object* v_x_1341_){
_start:
{
size_t v_a_boxed_1342_; lean_object* v_res_1343_; 
v_a_boxed_1342_ = lean_unbox_usize(v_a_1340_);
lean_dec(v_a_1340_);
v_res_1343_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__1_spec__4(v_00_u03b2_1339_, v_a_boxed_1342_, v_x_1341_);
lean_dec(v_x_1341_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1344_, lean_object* v_i_1345_, lean_object* v_source_1346_, lean_object* v_target_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2___redArg(v_i_1345_, v_source_1346_, v_target_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1349_, lean_object* v_x_1350_, lean_object* v_x_1351_){
_start:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1350_, v_x_1351_);
return v___x_1352_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_stripMData___closed__0(void){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1353_ = lean_box(0);
v___x_1354_ = lean_unsigned_to_nat(16u);
v___x_1355_ = lean_mk_array(v___x_1354_, v___x_1353_);
return v___x_1355_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_stripMData___closed__1(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = lean_obj_once(&l_Lean_Elab_RawTerm_stripMData___closed__0, &l_Lean_Elab_RawTerm_stripMData___closed__0_once, _init_l_Lean_Elab_RawTerm_stripMData___closed__0);
v___x_1357_ = lean_unsigned_to_nat(0u);
v___x_1358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
lean_ctor_set(v___x_1358_, 1, v___x_1356_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_stripMData(lean_object* v_e_1359_){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v_fst_1362_; 
v___x_1360_ = lean_obj_once(&l_Lean_Elab_RawTerm_stripMData___closed__1, &l_Lean_Elab_RawTerm_stripMData___closed__1_once, _init_l_Lean_Elab_RawTerm_stripMData___closed__1);
v___x_1361_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_stripMData_go(v_e_1359_, v___x_1360_);
v_fst_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc(v_fst_1362_);
lean_dec_ref(v___x_1361_);
return v_fst_1362_;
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
