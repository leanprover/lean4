// Lean compiler output
// Module: Lean.Meta.AbstractMVars
// Imports: public import Lean.Meta.Basic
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
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_get(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableLevelMVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_instBEqLevelMVarId_beq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_MetavarContext_getDecl(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelMax_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelIMax_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getLevelDepth(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParamsArray(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_AbstractMVarsResult_numMVars(lean_object*);
lean_object* l_Lean_Meta_lambdaMetaTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLambda(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__0 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__0_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__1 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__1_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__2 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__2_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__3 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__3_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__4 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__4_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__5 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__5_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__6 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__6_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__7 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__7_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__8 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__8_value;
static const lean_ctor_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__2_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__3_value)}};
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__9 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__9_value;
static const lean_ctor_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__9_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__4_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__5_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__6_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__7_value)}};
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__10 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__10_value;
static const lean_ctor_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__10_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__8_value)}};
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__11 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__11_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_get, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__11_value)} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__12 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__12_value;
static const lean_closure_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*7, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 7, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__12_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__0_value)} };
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__13 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__13_value;
static const lean_ctor_object l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__13_value),((lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__1_value)}};
static const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__14 = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__14_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM = (const lean_object*)&l_Lean_Meta_AbstractMVars_instMonadMCtxM___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_mkFreshId(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_mkFreshFVarId(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_abstMVar"};
static const lean_object* l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 80, 199, 96, 248, 174, 59, 88)}};
static const lean_object* l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__1 = (const lean_object*)&l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__0 = (const lean_object*)&l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__0_value;
static const lean_ctor_object l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__1 = (const lean_object*)&l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_abstractExprMVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_abstractMVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_abstractMVars___closed__0 = (const lean_object*)&l_Lean_Meta_abstractMVars___closed__0_value;
static lean_once_cell_t l_Lean_Meta_abstractMVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_abstractMVars___closed__1;
static lean_once_cell_t l_Lean_Meta_abstractMVars___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_abstractMVars___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_abstractMVars(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_openAbstractMVarsResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_openAbstractMVarsResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0(lean_object* v_____do__lift_1_, lean_object* v___y_2_){
_start:
{
lean_object* v_mctx_3_; lean_object* v___x_4_; 
v_mctx_3_ = lean_ctor_get(v_____do__lift_1_, 2);
lean_inc_ref(v_mctx_3_);
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_mctx_3_);
lean_ctor_set(v___x_4_, 1, v___y_2_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0___boxed(lean_object* v_____do__lift_5_, lean_object* v___y_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0(v_____do__lift_5_, v___y_6_);
lean_dec_ref(v_____do__lift_5_);
return v_res_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__1(lean_object* v_f_8_, lean_object* v___y_9_){
_start:
{
lean_object* v_ngen_10_; lean_object* v_lctx_11_; lean_object* v_mctx_12_; lean_object* v_nextParamIdx_13_; lean_object* v_paramNames_14_; lean_object* v_fvars_15_; lean_object* v_mvars_16_; lean_object* v_lmap_17_; lean_object* v_emap_18_; uint8_t v_abstractLevels_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_29_; 
v_ngen_10_ = lean_ctor_get(v___y_9_, 0);
v_lctx_11_ = lean_ctor_get(v___y_9_, 1);
v_mctx_12_ = lean_ctor_get(v___y_9_, 2);
v_nextParamIdx_13_ = lean_ctor_get(v___y_9_, 3);
v_paramNames_14_ = lean_ctor_get(v___y_9_, 4);
v_fvars_15_ = lean_ctor_get(v___y_9_, 5);
v_mvars_16_ = lean_ctor_get(v___y_9_, 6);
v_lmap_17_ = lean_ctor_get(v___y_9_, 7);
v_emap_18_ = lean_ctor_get(v___y_9_, 8);
v_abstractLevels_19_ = lean_ctor_get_uint8(v___y_9_, sizeof(void*)*9);
v_isSharedCheck_29_ = !lean_is_exclusive(v___y_9_);
if (v_isSharedCheck_29_ == 0)
{
v___x_21_ = v___y_9_;
v_isShared_22_ = v_isSharedCheck_29_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_emap_18_);
lean_inc(v_lmap_17_);
lean_inc(v_mvars_16_);
lean_inc(v_fvars_15_);
lean_inc(v_paramNames_14_);
lean_inc(v_nextParamIdx_13_);
lean_inc(v_mctx_12_);
lean_inc(v_lctx_11_);
lean_inc(v_ngen_10_);
lean_dec(v___y_9_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_29_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_26_; 
v___x_23_ = lean_box(0);
v___x_24_ = lean_apply_1(v_f_8_, v_mctx_12_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 2, v___x_24_);
v___x_26_ = v___x_21_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_ngen_10_);
lean_ctor_set(v_reuseFailAlloc_28_, 1, v_lctx_11_);
lean_ctor_set(v_reuseFailAlloc_28_, 2, v___x_24_);
lean_ctor_set(v_reuseFailAlloc_28_, 3, v_nextParamIdx_13_);
lean_ctor_set(v_reuseFailAlloc_28_, 4, v_paramNames_14_);
lean_ctor_set(v_reuseFailAlloc_28_, 5, v_fvars_15_);
lean_ctor_set(v_reuseFailAlloc_28_, 6, v_mvars_16_);
lean_ctor_set(v_reuseFailAlloc_28_, 7, v_lmap_17_);
lean_ctor_set(v_reuseFailAlloc_28_, 8, v_emap_18_);
lean_ctor_set_uint8(v_reuseFailAlloc_28_, sizeof(void*)*9, v_abstractLevels_19_);
v___x_26_ = v_reuseFailAlloc_28_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
lean_object* v___x_27_; 
v___x_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_23_);
lean_ctor_set(v___x_27_, 1, v___x_26_);
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_mkFreshId(lean_object* v_a_61_){
_start:
{
lean_object* v_ngen_62_; lean_object* v_lctx_63_; lean_object* v_mctx_64_; lean_object* v_nextParamIdx_65_; lean_object* v_paramNames_66_; lean_object* v_fvars_67_; lean_object* v_mvars_68_; lean_object* v_lmap_69_; lean_object* v_emap_70_; uint8_t v_abstractLevels_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_91_; 
v_ngen_62_ = lean_ctor_get(v_a_61_, 0);
v_lctx_63_ = lean_ctor_get(v_a_61_, 1);
v_mctx_64_ = lean_ctor_get(v_a_61_, 2);
v_nextParamIdx_65_ = lean_ctor_get(v_a_61_, 3);
v_paramNames_66_ = lean_ctor_get(v_a_61_, 4);
v_fvars_67_ = lean_ctor_get(v_a_61_, 5);
v_mvars_68_ = lean_ctor_get(v_a_61_, 6);
v_lmap_69_ = lean_ctor_get(v_a_61_, 7);
v_emap_70_ = lean_ctor_get(v_a_61_, 8);
v_abstractLevels_71_ = lean_ctor_get_uint8(v_a_61_, sizeof(void*)*9);
v_isSharedCheck_91_ = !lean_is_exclusive(v_a_61_);
if (v_isSharedCheck_91_ == 0)
{
v___x_73_ = v_a_61_;
v_isShared_74_ = v_isSharedCheck_91_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_emap_70_);
lean_inc(v_lmap_69_);
lean_inc(v_mvars_68_);
lean_inc(v_fvars_67_);
lean_inc(v_paramNames_66_);
lean_inc(v_nextParamIdx_65_);
lean_inc(v_mctx_64_);
lean_inc(v_lctx_63_);
lean_inc(v_ngen_62_);
lean_dec(v_a_61_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_91_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v_namePrefix_75_; lean_object* v_idx_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_90_; 
v_namePrefix_75_ = lean_ctor_get(v_ngen_62_, 0);
v_idx_76_ = lean_ctor_get(v_ngen_62_, 1);
v_isSharedCheck_90_ = !lean_is_exclusive(v_ngen_62_);
if (v_isSharedCheck_90_ == 0)
{
v___x_78_ = v_ngen_62_;
v_isShared_79_ = v_isSharedCheck_90_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_idx_76_);
lean_inc(v_namePrefix_75_);
lean_dec(v_ngen_62_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_90_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_84_; 
lean_inc(v_idx_76_);
lean_inc(v_namePrefix_75_);
v___x_80_ = l_Lean_Name_num___override(v_namePrefix_75_, v_idx_76_);
v___x_81_ = lean_unsigned_to_nat(1u);
v___x_82_ = lean_nat_add(v_idx_76_, v___x_81_);
lean_dec(v_idx_76_);
if (v_isShared_79_ == 0)
{
lean_ctor_set(v___x_78_, 1, v___x_82_);
v___x_84_ = v___x_78_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_namePrefix_75_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v___x_82_);
v___x_84_ = v_reuseFailAlloc_89_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
lean_object* v___x_86_; 
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 0, v___x_84_);
v___x_86_ = v___x_73_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_lctx_63_);
lean_ctor_set(v_reuseFailAlloc_88_, 2, v_mctx_64_);
lean_ctor_set(v_reuseFailAlloc_88_, 3, v_nextParamIdx_65_);
lean_ctor_set(v_reuseFailAlloc_88_, 4, v_paramNames_66_);
lean_ctor_set(v_reuseFailAlloc_88_, 5, v_fvars_67_);
lean_ctor_set(v_reuseFailAlloc_88_, 6, v_mvars_68_);
lean_ctor_set(v_reuseFailAlloc_88_, 7, v_lmap_69_);
lean_ctor_set(v_reuseFailAlloc_88_, 8, v_emap_70_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*9, v_abstractLevels_71_);
v___x_86_ = v_reuseFailAlloc_88_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_87_; 
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_80_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
return v___x_87_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_mkFreshFVarId(lean_object* v_a_92_){
_start:
{
lean_object* v___x_93_; lean_object* v_fst_94_; lean_object* v_snd_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_102_; 
v___x_93_ = l_Lean_Meta_AbstractMVars_mkFreshId(v_a_92_);
v_fst_94_ = lean_ctor_get(v___x_93_, 0);
v_snd_95_ = lean_ctor_get(v___x_93_, 1);
v_isSharedCheck_102_ = !lean_is_exclusive(v___x_93_);
if (v_isSharedCheck_102_ == 0)
{
v___x_97_ = v___x_93_;
v_isShared_98_ = v_isSharedCheck_102_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_snd_95_);
lean_inc(v_fst_94_);
lean_dec(v___x_93_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_102_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___x_100_; 
if (v_isShared_98_ == 0)
{
v___x_100_ = v___x_97_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_fst_94_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_snd_95_);
v___x_100_ = v_reuseFailAlloc_101_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
return v___x_100_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
if (!lean_is_scalar(v_x_104_))
{
lean_object* v_key_105_; lean_object* v_value_106_; lean_object* v_tail_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_130_; 
v_key_105_ = lean_ctor_get(v_x_104_, 0);
v_value_106_ = lean_ctor_get(v_x_104_, 1);
v_tail_107_ = lean_ctor_get(v_x_104_, 2);
v_isSharedCheck_130_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_130_ == 0)
{
v___x_109_ = v_x_104_;
v_isShared_110_ = v_isSharedCheck_130_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_tail_107_);
lean_inc(v_value_106_);
lean_inc(v_key_105_);
lean_dec(v_x_104_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_130_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; uint64_t v_fold_115_; uint64_t v___x_116_; uint64_t v___x_117_; uint64_t v___x_118_; size_t v___x_119_; size_t v___x_120_; size_t v___x_121_; size_t v___x_122_; size_t v___x_123_; lean_object* v___x_124_; lean_object* v___x_126_; 
v___x_111_ = lean_array_get_size(v_x_103_);
v___x_112_ = l_Lean_instHashableLevelMVarId_hash(v_key_105_);
v___x_113_ = 32ULL;
v___x_114_ = lean_uint64_shift_right(v___x_112_, v___x_113_);
v_fold_115_ = lean_uint64_xor(v___x_112_, v___x_114_);
v___x_116_ = 16ULL;
v___x_117_ = lean_uint64_shift_right(v_fold_115_, v___x_116_);
v___x_118_ = lean_uint64_xor(v_fold_115_, v___x_117_);
v___x_119_ = lean_uint64_to_usize(v___x_118_);
v___x_120_ = lean_usize_of_nat(v___x_111_);
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_sub(v___x_120_, v___x_121_);
v___x_123_ = lean_usize_land(v___x_119_, v___x_122_);
v___x_124_ = lean_array_uget_borrowed(v_x_103_, v___x_123_);
lean_inc(v___x_124_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v___x_124_);
v___x_126_ = v___x_109_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_key_105_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_value_106_);
lean_ctor_set(v_reuseFailAlloc_129_, 2, v___x_124_);
v___x_126_ = v_reuseFailAlloc_129_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_127_; 
v___x_127_ = lean_array_uset(v_x_103_, v___x_123_, v___x_126_);
v_x_103_ = v___x_127_;
v_x_104_ = v_tail_107_;
goto _start;
}
}
}
else
{
return v_x_103_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4___redArg(lean_object* v_i_131_, lean_object* v_source_132_, lean_object* v_target_133_){
_start:
{
lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_134_ = lean_array_get_size(v_source_132_);
v___x_135_ = lean_nat_dec_lt(v_i_131_, v___x_134_);
if (v___x_135_ == 0)
{
lean_dec_ref(v_source_132_);
lean_dec(v_i_131_);
return v_target_133_;
}
else
{
lean_object* v_xs_136_; lean_object* v_es_137_; lean_object* v___x_138_; lean_object* v_source_139_; lean_object* v_target_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v_xs_136_ = lean_ensure_exclusive_array(v_source_132_);
v_es_137_ = lean_array_fget_borrowed(v_xs_136_, v_i_131_);
v___x_138_ = lean_box(0);
v_source_139_ = lean_array_fset_exclusive_no_dec(v_xs_136_, v_i_131_, v___x_138_);
v_target_140_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5___redArg(v_target_133_, v_es_137_);
v___x_141_ = lean_unsigned_to_nat(1u);
v___x_142_ = lean_nat_add(v_i_131_, v___x_141_);
lean_dec(v_i_131_);
v_i_131_ = v___x_142_;
v_source_132_ = v_source_139_;
v_target_133_ = v_target_140_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3___redArg(lean_object* v_data_144_){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v_nbuckets_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_145_ = lean_array_get_size(v_data_144_);
v___x_146_ = lean_unsigned_to_nat(2u);
v_nbuckets_147_ = lean_nat_mul(v___x_145_, v___x_146_);
v___x_148_ = lean_unsigned_to_nat(0u);
v___x_149_ = lean_box(0);
v___x_150_ = lean_mk_array(v_nbuckets_147_, v___x_149_);
v___x_151_ = lean_array_propagate_mark(v_data_144_, v___x_150_);
v___x_152_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4___redArg(v___x_148_, v_data_144_, v___x_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4___redArg(lean_object* v_a_153_, lean_object* v_b_154_, lean_object* v_x_155_){
_start:
{
if (!lean_is_scalar(v_x_155_))
{
lean_object* v_key_156_; lean_object* v_value_157_; lean_object* v_tail_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_170_; 
v_key_156_ = lean_ctor_get(v_x_155_, 0);
v_value_157_ = lean_ctor_get(v_x_155_, 1);
v_tail_158_ = lean_ctor_get(v_x_155_, 2);
v_isSharedCheck_170_ = !lean_is_exclusive(v_x_155_);
if (v_isSharedCheck_170_ == 0)
{
v___x_160_ = v_x_155_;
v_isShared_161_ = v_isSharedCheck_170_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_tail_158_);
lean_inc(v_value_157_);
lean_inc(v_key_156_);
lean_dec(v_x_155_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_170_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
uint8_t v___x_162_; 
v___x_162_ = l_Lean_instBEqLevelMVarId_beq(v_key_156_, v_a_153_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_163_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4___redArg(v_a_153_, v_b_154_, v_tail_158_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 2, v___x_163_);
v___x_165_ = v___x_160_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_key_156_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_value_157_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v___x_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
else
{
lean_object* v___x_168_; 
lean_dec(v_value_157_);
lean_dec(v_key_156_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v_b_154_);
lean_ctor_set(v___x_160_, 0, v_a_153_);
v___x_168_ = v___x_160_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_a_153_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_b_154_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_tail_158_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
}
}
else
{
lean_dec(v_b_154_);
lean_dec(v_a_153_);
return v_x_155_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg(lean_object* v_a_171_, lean_object* v_x_172_){
_start:
{
if (!lean_is_scalar(v_x_172_))
{
lean_object* v_key_174_; lean_object* v_tail_175_; uint8_t v___x_176_; 
v_key_174_ = lean_ctor_get(v_x_172_, 0);
v_tail_175_ = lean_ctor_get(v_x_172_, 2);
v___x_176_ = l_Lean_instBEqLevelMVarId_beq(v_key_174_, v_a_171_);
if (v___x_176_ == 0)
{
v_x_172_ = v_tail_175_;
goto _start;
}
else
{
return v___x_176_;
}
}
else
{
uint8_t v___x_173_; 
v___x_173_ = 0;
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg___boxed(lean_object* v_a_178_, lean_object* v_x_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg(v_a_178_, v_x_179_);
lean_dec(v_x_179_);
lean_dec(v_a_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1___redArg(lean_object* v_m_182_, lean_object* v_a_183_, lean_object* v_b_184_){
_start:
{
lean_object* v_size_185_; lean_object* v_buckets_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_229_; 
v_size_185_ = lean_ctor_get(v_m_182_, 0);
v_buckets_186_ = lean_ctor_get(v_m_182_, 1);
v_isSharedCheck_229_ = !lean_is_exclusive(v_m_182_);
if (v_isSharedCheck_229_ == 0)
{
v___x_188_ = v_m_182_;
v_isShared_189_ = v_isSharedCheck_229_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_buckets_186_);
lean_inc(v_size_185_);
lean_dec(v_m_182_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_229_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; uint64_t v_fold_194_; uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; size_t v___x_198_; size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v_bkt_203_; uint8_t v___x_204_; 
v___x_190_ = lean_array_get_size(v_buckets_186_);
v___x_191_ = l_Lean_instHashableLevelMVarId_hash(v_a_183_);
v___x_192_ = 32ULL;
v___x_193_ = lean_uint64_shift_right(v___x_191_, v___x_192_);
v_fold_194_ = lean_uint64_xor(v___x_191_, v___x_193_);
v___x_195_ = 16ULL;
v___x_196_ = lean_uint64_shift_right(v_fold_194_, v___x_195_);
v___x_197_ = lean_uint64_xor(v_fold_194_, v___x_196_);
v___x_198_ = lean_uint64_to_usize(v___x_197_);
v___x_199_ = lean_usize_of_nat(v___x_190_);
v___x_200_ = ((size_t)1ULL);
v___x_201_ = lean_usize_sub(v___x_199_, v___x_200_);
v___x_202_ = lean_usize_land(v___x_198_, v___x_201_);
v_bkt_203_ = lean_array_uget_borrowed(v_buckets_186_, v___x_202_);
v___x_204_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg(v_a_183_, v_bkt_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v_size_x27_206_; lean_object* v___x_207_; lean_object* v_buckets_x27_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_205_ = lean_unsigned_to_nat(1u);
v_size_x27_206_ = lean_nat_add(v_size_185_, v___x_205_);
lean_dec(v_size_185_);
lean_inc(v_bkt_203_);
v___x_207_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_207_, 0, v_a_183_);
lean_ctor_set(v___x_207_, 1, v_b_184_);
lean_ctor_set(v___x_207_, 2, v_bkt_203_);
v_buckets_x27_208_ = lean_array_uset(v_buckets_186_, v___x_202_, v___x_207_);
v___x_209_ = lean_unsigned_to_nat(4u);
v___x_210_ = lean_nat_mul(v_size_x27_206_, v___x_209_);
v___x_211_ = lean_unsigned_to_nat(3u);
v___x_212_ = lean_nat_div(v___x_210_, v___x_211_);
lean_dec(v___x_210_);
v___x_213_ = lean_array_get_size(v_buckets_x27_208_);
v___x_214_ = lean_nat_dec_le(v___x_212_, v___x_213_);
lean_dec(v___x_212_);
if (v___x_214_ == 0)
{
lean_object* v_val_215_; lean_object* v___x_217_; 
v_val_215_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3___redArg(v_buckets_x27_208_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v_val_215_);
lean_ctor_set(v___x_188_, 0, v_size_x27_206_);
v___x_217_ = v___x_188_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v_size_x27_206_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_val_215_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
else
{
lean_object* v___x_220_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v_buckets_x27_208_);
lean_ctor_set(v___x_188_, 0, v_size_x27_206_);
v___x_220_ = v___x_188_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_size_x27_206_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_buckets_x27_208_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
else
{
lean_object* v___x_222_; lean_object* v_buckets_x27_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
lean_inc(v_bkt_203_);
v___x_222_ = lean_box(0);
v_buckets_x27_223_ = lean_array_uset(v_buckets_186_, v___x_202_, v___x_222_);
v___x_224_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4___redArg(v_a_183_, v_b_184_, v_bkt_203_);
v___x_225_ = lean_array_uset(v_buckets_x27_223_, v___x_202_, v___x_224_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v___x_225_);
v___x_227_ = v___x_188_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v_size_185_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v___x_225_);
v___x_227_ = v_reuseFailAlloc_228_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
return v___x_227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg(lean_object* v_a_230_, lean_object* v_x_231_){
_start:
{
if (!lean_is_scalar(v_x_231_))
{
lean_object* v_key_233_; lean_object* v_value_234_; lean_object* v_tail_235_; uint8_t v___x_236_; 
v_key_233_ = lean_ctor_get(v_x_231_, 0);
v_value_234_ = lean_ctor_get(v_x_231_, 1);
v_tail_235_ = lean_ctor_get(v_x_231_, 2);
v___x_236_ = l_Lean_instBEqLevelMVarId_beq(v_key_233_, v_a_230_);
if (v___x_236_ == 0)
{
v_x_231_ = v_tail_235_;
goto _start;
}
else
{
lean_object* v___x_238_; 
lean_inc(v_value_234_);
v___x_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_238_, 0, v_value_234_);
return v___x_238_;
}
}
else
{
lean_object* v___x_232_; 
v___x_232_ = lean_box(0);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg___boxed(lean_object* v_a_239_, lean_object* v_x_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg(v_a_239_, v_x_240_);
lean_dec(v_x_240_);
lean_dec(v_a_239_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg(lean_object* v_m_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_buckets_244_; lean_object* v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; uint64_t v___x_248_; uint64_t v_fold_249_; uint64_t v___x_250_; uint64_t v___x_251_; uint64_t v___x_252_; size_t v___x_253_; size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v_buckets_244_ = lean_ctor_get(v_m_242_, 1);
v___x_245_ = lean_array_get_size(v_buckets_244_);
v___x_246_ = l_Lean_instHashableLevelMVarId_hash(v_a_243_);
v___x_247_ = 32ULL;
v___x_248_ = lean_uint64_shift_right(v___x_246_, v___x_247_);
v_fold_249_ = lean_uint64_xor(v___x_246_, v___x_248_);
v___x_250_ = 16ULL;
v___x_251_ = lean_uint64_shift_right(v_fold_249_, v___x_250_);
v___x_252_ = lean_uint64_xor(v_fold_249_, v___x_251_);
v___x_253_ = lean_uint64_to_usize(v___x_252_);
v___x_254_ = lean_usize_of_nat(v___x_245_);
v___x_255_ = ((size_t)1ULL);
v___x_256_ = lean_usize_sub(v___x_254_, v___x_255_);
v___x_257_ = lean_usize_land(v___x_253_, v___x_256_);
v___x_258_ = lean_array_uget_borrowed(v_buckets_244_, v___x_257_);
v___x_259_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg(v_a_243_, v___x_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg___boxed(lean_object* v_m_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg(v_m_260_, v_a_261_);
lean_dec(v_a_261_);
lean_dec_ref(v_m_260_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(lean_object* v_u_266_, lean_object* v_a_267_){
_start:
{
uint8_t v_abstractLevels_268_; 
v_abstractLevels_268_ = lean_ctor_get_uint8(v_a_267_, sizeof(void*)*9);
if (v_abstractLevels_268_ == 0)
{
lean_object* v___x_269_; 
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v_u_266_);
lean_ctor_set(v___x_269_, 1, v_a_267_);
return v___x_269_;
}
else
{
lean_object* v_ngen_270_; lean_object* v_lctx_271_; lean_object* v_mctx_272_; lean_object* v_nextParamIdx_273_; lean_object* v_paramNames_274_; lean_object* v_fvars_275_; lean_object* v_mvars_276_; lean_object* v_lmap_277_; lean_object* v_emap_278_; uint8_t v___x_279_; 
v_ngen_270_ = lean_ctor_get(v_a_267_, 0);
v_lctx_271_ = lean_ctor_get(v_a_267_, 1);
v_mctx_272_ = lean_ctor_get(v_a_267_, 2);
v_nextParamIdx_273_ = lean_ctor_get(v_a_267_, 3);
v_paramNames_274_ = lean_ctor_get(v_a_267_, 4);
v_fvars_275_ = lean_ctor_get(v_a_267_, 5);
v_mvars_276_ = lean_ctor_get(v_a_267_, 6);
v_lmap_277_ = lean_ctor_get(v_a_267_, 7);
v_emap_278_ = lean_ctor_get(v_a_267_, 8);
v___x_279_ = l_Lean_Level_hasMVar(v_u_266_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; 
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v_u_266_);
lean_ctor_set(v___x_280_, 1, v_a_267_);
return v___x_280_;
}
else
{
switch(lean_obj_tag(v_u_266_))
{
case 1:
{
lean_object* v_a_281_; lean_object* v___x_282_; lean_object* v_fst_283_; lean_object* v_snd_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_298_; 
v_a_281_ = lean_ctor_get(v_u_266_, 0);
lean_inc(v_a_281_);
v___x_282_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_a_281_, v_a_267_);
v_fst_283_ = lean_ctor_get(v___x_282_, 0);
v_snd_284_ = lean_ctor_get(v___x_282_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_282_);
if (v_isSharedCheck_298_ == 0)
{
v___x_286_ = v___x_282_;
v_isShared_287_ = v_isSharedCheck_298_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_snd_284_);
lean_inc(v_fst_283_);
lean_dec(v___x_282_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_298_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
size_t v___x_288_; size_t v___x_289_; uint8_t v___x_290_; 
v___x_288_ = lean_ptr_addr(v_a_281_);
v___x_289_ = lean_ptr_addr(v_fst_283_);
v___x_290_ = lean_usize_dec_eq(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_293_; 
lean_dec_ref_known(v_u_266_, 1);
v___x_291_ = l_Lean_Level_succ___override(v_fst_283_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 0, v___x_291_);
v___x_293_ = v___x_286_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v_snd_284_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
else
{
lean_object* v___x_296_; 
lean_dec(v_fst_283_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 0, v_u_266_);
v___x_296_ = v___x_286_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_u_266_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_snd_284_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
case 2:
{
lean_object* v_a_299_; lean_object* v_a_300_; lean_object* v___x_301_; lean_object* v_fst_302_; lean_object* v_snd_303_; lean_object* v___x_304_; lean_object* v_fst_305_; lean_object* v_snd_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_328_; 
v_a_299_ = lean_ctor_get(v_u_266_, 0);
v_a_300_ = lean_ctor_get(v_u_266_, 1);
lean_inc(v_a_299_);
v___x_301_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_a_299_, v_a_267_);
v_fst_302_ = lean_ctor_get(v___x_301_, 0);
lean_inc(v_fst_302_);
v_snd_303_ = lean_ctor_get(v___x_301_, 1);
lean_inc(v_snd_303_);
lean_dec_ref(v___x_301_);
lean_inc(v_a_300_);
v___x_304_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_a_300_, v_snd_303_);
v_fst_305_ = lean_ctor_get(v___x_304_, 0);
v_snd_306_ = lean_ctor_get(v___x_304_, 1);
v_isSharedCheck_328_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_328_ == 0)
{
v___x_308_ = v___x_304_;
v_isShared_309_ = v_isSharedCheck_328_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_snd_306_);
lean_inc(v_fst_305_);
lean_dec(v___x_304_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_328_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
size_t v___x_310_; size_t v___x_311_; uint8_t v___x_312_; 
v___x_310_ = lean_ptr_addr(v_a_299_);
v___x_311_ = lean_ptr_addr(v_fst_302_);
v___x_312_ = lean_usize_dec_eq(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_315_; 
lean_dec_ref_known(v_u_266_, 2);
v___x_313_ = l_Lean_mkLevelMax_x27(v_fst_302_, v_fst_305_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v___x_313_);
v___x_315_ = v___x_308_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_snd_306_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
else
{
size_t v___x_317_; size_t v___x_318_; uint8_t v___x_319_; 
v___x_317_ = lean_ptr_addr(v_a_300_);
v___x_318_ = lean_ptr_addr(v_fst_305_);
v___x_319_ = lean_usize_dec_eq(v___x_317_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; lean_object* v___x_322_; 
lean_dec_ref_known(v_u_266_, 2);
v___x_320_ = l_Lean_mkLevelMax_x27(v_fst_302_, v_fst_305_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v___x_320_);
v___x_322_ = v___x_308_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_320_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_snd_306_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_324_ = l_Lean_simpLevelMax_x27(v_fst_302_, v_fst_305_, v_u_266_);
lean_dec_ref_known(v_u_266_, 2);
lean_dec(v_fst_305_);
lean_dec(v_fst_302_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v___x_324_);
v___x_326_ = v___x_308_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_snd_306_);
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
case 3:
{
lean_object* v_a_329_; lean_object* v_a_330_; lean_object* v___x_331_; lean_object* v_fst_332_; lean_object* v_snd_333_; lean_object* v___x_334_; lean_object* v_fst_335_; lean_object* v_snd_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_358_; 
v_a_329_ = lean_ctor_get(v_u_266_, 0);
v_a_330_ = lean_ctor_get(v_u_266_, 1);
lean_inc(v_a_329_);
v___x_331_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_a_329_, v_a_267_);
v_fst_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc(v_fst_332_);
v_snd_333_ = lean_ctor_get(v___x_331_, 1);
lean_inc(v_snd_333_);
lean_dec_ref(v___x_331_);
lean_inc(v_a_330_);
v___x_334_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_a_330_, v_snd_333_);
v_fst_335_ = lean_ctor_get(v___x_334_, 0);
v_snd_336_ = lean_ctor_get(v___x_334_, 1);
v_isSharedCheck_358_ = !lean_is_exclusive(v___x_334_);
if (v_isSharedCheck_358_ == 0)
{
v___x_338_ = v___x_334_;
v_isShared_339_ = v_isSharedCheck_358_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_snd_336_);
lean_inc(v_fst_335_);
lean_dec(v___x_334_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_358_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
size_t v___x_340_; size_t v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_ptr_addr(v_a_329_);
v___x_341_ = lean_ptr_addr(v_fst_332_);
v___x_342_ = lean_usize_dec_eq(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_345_; 
lean_dec_ref_known(v_u_266_, 2);
v___x_343_ = l_Lean_mkLevelIMax_x27(v_fst_332_, v_fst_335_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_343_);
v___x_345_ = v___x_338_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_snd_336_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
else
{
size_t v___x_347_; size_t v___x_348_; uint8_t v___x_349_; 
v___x_347_ = lean_ptr_addr(v_a_330_);
v___x_348_ = lean_ptr_addr(v_fst_335_);
v___x_349_ = lean_usize_dec_eq(v___x_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_352_; 
lean_dec_ref_known(v_u_266_, 2);
v___x_350_ = l_Lean_mkLevelIMax_x27(v_fst_332_, v_fst_335_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_350_);
v___x_352_ = v___x_338_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_snd_336_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
else
{
lean_object* v___x_354_; lean_object* v___x_356_; 
v___x_354_ = l_Lean_simpLevelIMax_x27(v_fst_332_, v_fst_335_, v_u_266_);
lean_dec_ref_known(v_u_266_, 2);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_354_);
v___x_356_ = v___x_338_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_snd_336_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
}
}
}
case 5:
{
lean_object* v_a_359_; lean_object* v_depth_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v_a_359_ = lean_ctor_get(v_u_266_, 0);
v_depth_360_ = lean_ctor_get(v_mctx_272_, 0);
lean_inc(v_a_359_);
v___x_361_ = l_Lean_MetavarContext_getLevelDepth(v_mctx_272_, v_a_359_);
v___x_362_ = lean_nat_dec_eq(v___x_361_, v_depth_360_);
lean_dec(v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
v___x_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_363_, 0, v_u_266_);
lean_ctor_set(v___x_363_, 1, v_a_267_);
return v___x_363_;
}
else
{
lean_object* v___x_364_; 
lean_inc(v_a_359_);
lean_dec_ref_known(v_u_266_, 1);
v___x_364_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg(v_lmap_277_, v_a_359_);
if (!lean_is_scalar(v___x_364_))
{
lean_object* v_val_389_; lean_object* v___x_390_; 
lean_dec(v_a_359_);
v_val_389_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_val_389_);
lean_dec_ref_known(v___x_364_, 1);
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v_val_389_);
lean_ctor_set(v___x_390_, 1, v_a_267_);
return v___x_390_;
}
else
{
lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_379_; 
lean_inc_ref(v_emap_278_);
lean_inc_ref(v_lmap_277_);
lean_inc_ref(v_mvars_276_);
lean_inc_ref(v_fvars_275_);
lean_inc_ref(v_paramNames_274_);
lean_inc(v_nextParamIdx_273_);
lean_inc_ref(v_mctx_272_);
lean_inc_ref(v_lctx_271_);
lean_inc_ref(v_ngen_270_);
v_isSharedCheck_379_ = !lean_is_exclusive(v_a_267_);
if (v_isSharedCheck_379_ == 0)
{
lean_object* v_unused_380_; lean_object* v_unused_381_; lean_object* v_unused_382_; lean_object* v_unused_383_; lean_object* v_unused_384_; lean_object* v_unused_385_; lean_object* v_unused_386_; lean_object* v_unused_387_; lean_object* v_unused_388_; 
v_unused_380_ = lean_ctor_get(v_a_267_, 8);
lean_dec(v_unused_380_);
v_unused_381_ = lean_ctor_get(v_a_267_, 7);
lean_dec(v_unused_381_);
v_unused_382_ = lean_ctor_get(v_a_267_, 6);
lean_dec(v_unused_382_);
v_unused_383_ = lean_ctor_get(v_a_267_, 5);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_a_267_, 4);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_a_267_, 3);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_a_267_, 2);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_a_267_, 1);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_a_267_, 0);
lean_dec(v_unused_388_);
v___x_366_ = v_a_267_;
v_isShared_367_ = v_isSharedCheck_379_;
goto v_resetjp_365_;
}
else
{
lean_dec(v_a_267_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_379_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_368_ = ((lean_object*)(l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars___closed__1));
lean_inc(v_nextParamIdx_273_);
v___x_369_ = l_Lean_Name_num___override(v___x_368_, v_nextParamIdx_273_);
lean_inc(v___x_369_);
v___x_370_ = l_Lean_mkLevelParam(v___x_369_);
v___x_371_ = lean_unsigned_to_nat(1u);
v___x_372_ = lean_nat_add(v_nextParamIdx_273_, v___x_371_);
lean_dec(v_nextParamIdx_273_);
v___x_373_ = lean_array_push(v_paramNames_274_, v___x_369_);
lean_inc(v___x_370_);
v___x_374_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1___redArg(v_lmap_277_, v_a_359_, v___x_370_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 7, v___x_374_);
lean_ctor_set(v___x_366_, 4, v___x_373_);
lean_ctor_set(v___x_366_, 3, v___x_372_);
v___x_376_ = v___x_366_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_ngen_270_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_lctx_271_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_mctx_272_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_fvars_275_);
lean_ctor_set(v_reuseFailAlloc_378_, 6, v_mvars_276_);
lean_ctor_set(v_reuseFailAlloc_378_, 7, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_378_, 8, v_emap_278_);
lean_ctor_set_uint8(v_reuseFailAlloc_378_, sizeof(void*)*9, v_abstractLevels_268_);
v___x_376_ = v_reuseFailAlloc_378_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v___x_377_; 
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_370_);
lean_ctor_set(v___x_377_, 1, v___x_376_);
return v___x_377_;
}
}
}
}
}
default: 
{
lean_object* v___x_391_; 
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v_u_266_);
lean_ctor_set(v___x_391_, 1, v_a_267_);
return v___x_391_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0(lean_object* v_00_u03b2_392_, lean_object* v_m_393_, lean_object* v_a_394_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___redArg(v_m_393_, v_a_394_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0___boxed(lean_object* v_00_u03b2_396_, lean_object* v_m_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0(v_00_u03b2_396_, v_m_397_, v_a_398_);
lean_dec(v_a_398_);
lean_dec_ref(v_m_397_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1(lean_object* v_00_u03b2_400_, lean_object* v_m_401_, lean_object* v_a_402_, lean_object* v_b_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1___redArg(v_m_401_, v_a_402_, v_b_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0(lean_object* v_00_u03b2_405_, lean_object* v_a_406_, lean_object* v_x_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___redArg(v_a_406_, v_x_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_409_, lean_object* v_a_410_, lean_object* v_x_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__0_spec__0(v_00_u03b2_409_, v_a_410_, v_x_411_);
lean_dec(v_x_411_);
lean_dec(v_a_410_);
return v_res_412_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2(lean_object* v_00_u03b2_413_, lean_object* v_a_414_, lean_object* v_x_415_){
_start:
{
uint8_t v___x_416_; 
v___x_416_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___redArg(v_a_414_, v_x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2___boxed(lean_object* v_00_u03b2_417_, lean_object* v_a_418_, lean_object* v_x_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__2(v_00_u03b2_417_, v_a_418_, v_x_419_);
lean_dec(v_x_419_);
lean_dec(v_a_418_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3(lean_object* v_00_u03b2_422_, lean_object* v_data_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3___redArg(v_data_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4(lean_object* v_00_u03b2_425_, lean_object* v_a_426_, lean_object* v_b_427_, lean_object* v_x_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__4___redArg(v_a_426_, v_b_427_, v_x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_430_, lean_object* v_i_431_, lean_object* v_source_432_, lean_object* v_target_433_){
_start:
{
lean_object* v___x_434_; 
v___x_434_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4___redArg(v_i_431_, v_source_432_, v_target_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_435_, lean_object* v_x_436_, lean_object* v_x_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars_spec__1_spec__3_spec__4_spec__5___redArg(v_x_436_, v_x_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__1(lean_object* v_e_439_, lean_object* v___y_440_){
_start:
{
uint8_t v___x_441_; 
v___x_441_ = l_Lean_Expr_hasMVar(v_e_439_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v_e_439_);
lean_ctor_set(v___x_442_, 1, v___y_440_);
return v___x_442_;
}
else
{
lean_object* v_ngen_443_; lean_object* v_lctx_444_; lean_object* v_mctx_445_; lean_object* v_nextParamIdx_446_; lean_object* v_paramNames_447_; lean_object* v_fvars_448_; lean_object* v_mvars_449_; lean_object* v_lmap_450_; lean_object* v_emap_451_; uint8_t v_abstractLevels_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_469_; 
v_ngen_443_ = lean_ctor_get(v___y_440_, 0);
v_lctx_444_ = lean_ctor_get(v___y_440_, 1);
v_mctx_445_ = lean_ctor_get(v___y_440_, 2);
v_nextParamIdx_446_ = lean_ctor_get(v___y_440_, 3);
v_paramNames_447_ = lean_ctor_get(v___y_440_, 4);
v_fvars_448_ = lean_ctor_get(v___y_440_, 5);
v_mvars_449_ = lean_ctor_get(v___y_440_, 6);
v_lmap_450_ = lean_ctor_get(v___y_440_, 7);
v_emap_451_ = lean_ctor_get(v___y_440_, 8);
v_abstractLevels_452_ = lean_ctor_get_uint8(v___y_440_, sizeof(void*)*9);
v_isSharedCheck_469_ = !lean_is_exclusive(v___y_440_);
if (v_isSharedCheck_469_ == 0)
{
v___x_454_ = v___y_440_;
v_isShared_455_ = v_isSharedCheck_469_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_emap_451_);
lean_inc(v_lmap_450_);
lean_inc(v_mvars_449_);
lean_inc(v_fvars_448_);
lean_inc(v_paramNames_447_);
lean_inc(v_nextParamIdx_446_);
lean_inc(v_mctx_445_);
lean_inc(v_lctx_444_);
lean_inc(v_ngen_443_);
lean_dec(v___y_440_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_469_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_456_; lean_object* v_fst_457_; lean_object* v_snd_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_468_; 
v___x_456_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_439_, v_mctx_445_);
v_fst_457_ = lean_ctor_get(v___x_456_, 0);
v_snd_458_ = lean_ctor_get(v___x_456_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_456_);
if (v_isSharedCheck_468_ == 0)
{
v___x_460_ = v___x_456_;
v_isShared_461_ = v_isSharedCheck_468_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_snd_458_);
lean_inc(v_fst_457_);
lean_dec(v___x_456_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_468_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 2, v_snd_458_);
v___x_463_ = v___x_454_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_ngen_443_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_lctx_444_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_snd_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_nextParamIdx_446_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v_paramNames_447_);
lean_ctor_set(v_reuseFailAlloc_467_, 5, v_fvars_448_);
lean_ctor_set(v_reuseFailAlloc_467_, 6, v_mvars_449_);
lean_ctor_set(v_reuseFailAlloc_467_, 7, v_lmap_450_);
lean_ctor_set(v_reuseFailAlloc_467_, 8, v_emap_451_);
lean_ctor_set_uint8(v_reuseFailAlloc_467_, sizeof(void*)*9, v_abstractLevels_452_);
v___x_463_ = v_reuseFailAlloc_467_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_object* v___x_465_; 
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 1, v___x_463_);
v___x_465_ = v___x_460_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_fst_457_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v___x_463_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg(lean_object* v_a_470_, lean_object* v_x_471_){
_start:
{
if (!lean_is_scalar(v_x_471_))
{
lean_object* v_key_473_; lean_object* v_value_474_; lean_object* v_tail_475_; uint8_t v___x_476_; 
v_key_473_ = lean_ctor_get(v_x_471_, 0);
v_value_474_ = lean_ctor_get(v_x_471_, 1);
v_tail_475_ = lean_ctor_get(v_x_471_, 2);
v___x_476_ = l_Lean_instBEqMVarId_beq(v_key_473_, v_a_470_);
if (v___x_476_ == 0)
{
v_x_471_ = v_tail_475_;
goto _start;
}
else
{
lean_object* v___x_478_; 
lean_inc(v_value_474_);
v___x_478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_478_, 0, v_value_474_);
return v___x_478_;
}
}
else
{
lean_object* v___x_472_; 
v___x_472_ = lean_box(0);
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg___boxed(lean_object* v_a_479_, lean_object* v_x_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg(v_a_479_, v_x_480_);
lean_dec(v_x_480_);
lean_dec(v_a_479_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg(lean_object* v_m_482_, lean_object* v_a_483_){
_start:
{
lean_object* v_buckets_484_; lean_object* v___x_485_; uint64_t v___x_486_; uint64_t v___x_487_; uint64_t v___x_488_; uint64_t v_fold_489_; uint64_t v___x_490_; uint64_t v___x_491_; uint64_t v___x_492_; size_t v___x_493_; size_t v___x_494_; size_t v___x_495_; size_t v___x_496_; size_t v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v_buckets_484_ = lean_ctor_get(v_m_482_, 1);
v___x_485_ = lean_array_get_size(v_buckets_484_);
v___x_486_ = l_Lean_instHashableMVarId_hash(v_a_483_);
v___x_487_ = 32ULL;
v___x_488_ = lean_uint64_shift_right(v___x_486_, v___x_487_);
v_fold_489_ = lean_uint64_xor(v___x_486_, v___x_488_);
v___x_490_ = 16ULL;
v___x_491_ = lean_uint64_shift_right(v_fold_489_, v___x_490_);
v___x_492_ = lean_uint64_xor(v_fold_489_, v___x_491_);
v___x_493_ = lean_uint64_to_usize(v___x_492_);
v___x_494_ = lean_usize_of_nat(v___x_485_);
v___x_495_ = ((size_t)1ULL);
v___x_496_ = lean_usize_sub(v___x_494_, v___x_495_);
v___x_497_ = lean_usize_land(v___x_493_, v___x_496_);
v___x_498_ = lean_array_uget_borrowed(v_buckets_484_, v___x_497_);
v___x_499_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg(v_a_483_, v___x_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg___boxed(lean_object* v_m_500_, lean_object* v_a_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg(v_m_500_, v_a_501_);
lean_dec(v_a_501_);
lean_dec_ref(v_m_500_);
return v_res_502_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg(lean_object* v_a_503_, lean_object* v_x_504_){
_start:
{
if (!lean_is_scalar(v_x_504_))
{
lean_object* v_key_506_; lean_object* v_tail_507_; uint8_t v___x_508_; 
v_key_506_ = lean_ctor_get(v_x_504_, 0);
v_tail_507_ = lean_ctor_get(v_x_504_, 2);
v___x_508_ = l_Lean_instBEqMVarId_beq(v_key_506_, v_a_503_);
if (v___x_508_ == 0)
{
v_x_504_ = v_tail_507_;
goto _start;
}
else
{
return v___x_508_;
}
}
else
{
uint8_t v___x_505_; 
v___x_505_ = 0;
return v___x_505_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg___boxed(lean_object* v_a_510_, lean_object* v_x_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg(v_a_510_, v_x_511_);
lean_dec(v_x_511_);
lean_dec(v_a_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5___redArg(lean_object* v_a_514_, lean_object* v_b_515_, lean_object* v_x_516_){
_start:
{
if (!lean_is_scalar(v_x_516_))
{
lean_object* v_key_517_; lean_object* v_value_518_; lean_object* v_tail_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_531_; 
v_key_517_ = lean_ctor_get(v_x_516_, 0);
v_value_518_ = lean_ctor_get(v_x_516_, 1);
v_tail_519_ = lean_ctor_get(v_x_516_, 2);
v_isSharedCheck_531_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_531_ == 0)
{
v___x_521_ = v_x_516_;
v_isShared_522_ = v_isSharedCheck_531_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_tail_519_);
lean_inc(v_value_518_);
lean_inc(v_key_517_);
lean_dec(v_x_516_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_531_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
uint8_t v___x_523_; 
v___x_523_ = l_Lean_instBEqMVarId_beq(v_key_517_, v_a_514_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_524_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5___redArg(v_a_514_, v_b_515_, v_tail_519_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 2, v___x_524_);
v___x_526_ = v___x_521_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_key_517_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_value_518_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
else
{
lean_object* v___x_529_; 
lean_dec(v_value_518_);
lean_dec(v_key_517_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 1, v_b_515_);
lean_ctor_set(v___x_521_, 0, v_a_514_);
v___x_529_ = v___x_521_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_514_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_b_515_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v_tail_519_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
else
{
lean_dec(v_b_515_);
lean_dec(v_a_514_);
return v_x_516_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7___redArg(lean_object* v_x_532_, lean_object* v_x_533_){
_start:
{
if (!lean_is_scalar(v_x_533_))
{
lean_object* v_key_534_; lean_object* v_value_535_; lean_object* v_tail_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_559_; 
v_key_534_ = lean_ctor_get(v_x_533_, 0);
v_value_535_ = lean_ctor_get(v_x_533_, 1);
v_tail_536_ = lean_ctor_get(v_x_533_, 2);
v_isSharedCheck_559_ = !lean_is_exclusive(v_x_533_);
if (v_isSharedCheck_559_ == 0)
{
v___x_538_ = v_x_533_;
v_isShared_539_ = v_isSharedCheck_559_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_tail_536_);
lean_inc(v_value_535_);
lean_inc(v_key_534_);
lean_dec(v_x_533_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_559_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; uint64_t v___x_541_; uint64_t v___x_542_; uint64_t v___x_543_; uint64_t v_fold_544_; uint64_t v___x_545_; uint64_t v___x_546_; uint64_t v___x_547_; size_t v___x_548_; size_t v___x_549_; size_t v___x_550_; size_t v___x_551_; size_t v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_540_ = lean_array_get_size(v_x_532_);
v___x_541_ = l_Lean_instHashableMVarId_hash(v_key_534_);
v___x_542_ = 32ULL;
v___x_543_ = lean_uint64_shift_right(v___x_541_, v___x_542_);
v_fold_544_ = lean_uint64_xor(v___x_541_, v___x_543_);
v___x_545_ = 16ULL;
v___x_546_ = lean_uint64_shift_right(v_fold_544_, v___x_545_);
v___x_547_ = lean_uint64_xor(v_fold_544_, v___x_546_);
v___x_548_ = lean_uint64_to_usize(v___x_547_);
v___x_549_ = lean_usize_of_nat(v___x_540_);
v___x_550_ = ((size_t)1ULL);
v___x_551_ = lean_usize_sub(v___x_549_, v___x_550_);
v___x_552_ = lean_usize_land(v___x_548_, v___x_551_);
v___x_553_ = lean_array_uget_borrowed(v_x_532_, v___x_552_);
lean_inc(v___x_553_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 2, v___x_553_);
v___x_555_ = v___x_538_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_key_534_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_value_535_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v___x_553_);
v___x_555_ = v_reuseFailAlloc_558_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
lean_object* v___x_556_; 
v___x_556_ = lean_array_uset(v_x_532_, v___x_552_, v___x_555_);
v_x_532_ = v___x_556_;
v_x_533_ = v_tail_536_;
goto _start;
}
}
}
else
{
return v_x_532_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5___redArg(lean_object* v_i_560_, lean_object* v_source_561_, lean_object* v_target_562_){
_start:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = lean_array_get_size(v_source_561_);
v___x_564_ = lean_nat_dec_lt(v_i_560_, v___x_563_);
if (v___x_564_ == 0)
{
lean_dec_ref(v_source_561_);
lean_dec(v_i_560_);
return v_target_562_;
}
else
{
lean_object* v_xs_565_; lean_object* v_es_566_; lean_object* v___x_567_; lean_object* v_source_568_; lean_object* v_target_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v_xs_565_ = lean_ensure_exclusive_array(v_source_561_);
v_es_566_ = lean_array_fget_borrowed(v_xs_565_, v_i_560_);
v___x_567_ = lean_box(0);
v_source_568_ = lean_array_fset_exclusive_no_dec(v_xs_565_, v_i_560_, v___x_567_);
v_target_569_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7___redArg(v_target_562_, v_es_566_);
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = lean_nat_add(v_i_560_, v___x_570_);
lean_dec(v_i_560_);
v_i_560_ = v___x_571_;
v_source_561_ = v_source_568_;
v_target_562_ = v_target_569_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4___redArg(lean_object* v_data_573_){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v_nbuckets_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_574_ = lean_array_get_size(v_data_573_);
v___x_575_ = lean_unsigned_to_nat(2u);
v_nbuckets_576_ = lean_nat_mul(v___x_574_, v___x_575_);
v___x_577_ = lean_unsigned_to_nat(0u);
v___x_578_ = lean_box(0);
v___x_579_ = lean_mk_array(v_nbuckets_576_, v___x_578_);
v___x_580_ = lean_array_propagate_mark(v_data_573_, v___x_579_);
v___x_581_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5___redArg(v___x_577_, v_data_573_, v___x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2___redArg(lean_object* v_m_582_, lean_object* v_a_583_, lean_object* v_b_584_){
_start:
{
lean_object* v_size_585_; lean_object* v_buckets_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_629_; 
v_size_585_ = lean_ctor_get(v_m_582_, 0);
v_buckets_586_ = lean_ctor_get(v_m_582_, 1);
v_isSharedCheck_629_ = !lean_is_exclusive(v_m_582_);
if (v_isSharedCheck_629_ == 0)
{
v___x_588_ = v_m_582_;
v_isShared_589_ = v_isSharedCheck_629_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_buckets_586_);
lean_inc(v_size_585_);
lean_dec(v_m_582_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_629_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; uint64_t v___x_591_; uint64_t v___x_592_; uint64_t v___x_593_; uint64_t v_fold_594_; uint64_t v___x_595_; uint64_t v___x_596_; uint64_t v___x_597_; size_t v___x_598_; size_t v___x_599_; size_t v___x_600_; size_t v___x_601_; size_t v___x_602_; lean_object* v_bkt_603_; uint8_t v___x_604_; 
v___x_590_ = lean_array_get_size(v_buckets_586_);
v___x_591_ = l_Lean_instHashableMVarId_hash(v_a_583_);
v___x_592_ = 32ULL;
v___x_593_ = lean_uint64_shift_right(v___x_591_, v___x_592_);
v_fold_594_ = lean_uint64_xor(v___x_591_, v___x_593_);
v___x_595_ = 16ULL;
v___x_596_ = lean_uint64_shift_right(v_fold_594_, v___x_595_);
v___x_597_ = lean_uint64_xor(v_fold_594_, v___x_596_);
v___x_598_ = lean_uint64_to_usize(v___x_597_);
v___x_599_ = lean_usize_of_nat(v___x_590_);
v___x_600_ = ((size_t)1ULL);
v___x_601_ = lean_usize_sub(v___x_599_, v___x_600_);
v___x_602_ = lean_usize_land(v___x_598_, v___x_601_);
v_bkt_603_ = lean_array_uget_borrowed(v_buckets_586_, v___x_602_);
v___x_604_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg(v_a_583_, v_bkt_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; lean_object* v_size_x27_606_; lean_object* v___x_607_; lean_object* v_buckets_x27_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_605_ = lean_unsigned_to_nat(1u);
v_size_x27_606_ = lean_nat_add(v_size_585_, v___x_605_);
lean_dec(v_size_585_);
lean_inc(v_bkt_603_);
v___x_607_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_607_, 0, v_a_583_);
lean_ctor_set(v___x_607_, 1, v_b_584_);
lean_ctor_set(v___x_607_, 2, v_bkt_603_);
v_buckets_x27_608_ = lean_array_uset(v_buckets_586_, v___x_602_, v___x_607_);
v___x_609_ = lean_unsigned_to_nat(4u);
v___x_610_ = lean_nat_mul(v_size_x27_606_, v___x_609_);
v___x_611_ = lean_unsigned_to_nat(3u);
v___x_612_ = lean_nat_div(v___x_610_, v___x_611_);
lean_dec(v___x_610_);
v___x_613_ = lean_array_get_size(v_buckets_x27_608_);
v___x_614_ = lean_nat_dec_le(v___x_612_, v___x_613_);
lean_dec(v___x_612_);
if (v___x_614_ == 0)
{
lean_object* v_val_615_; lean_object* v___x_617_; 
v_val_615_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4___redArg(v_buckets_x27_608_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 1, v_val_615_);
lean_ctor_set(v___x_588_, 0, v_size_x27_606_);
v___x_617_ = v___x_588_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_size_x27_606_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v_val_615_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
else
{
lean_object* v___x_620_; 
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 1, v_buckets_x27_608_);
lean_ctor_set(v___x_588_, 0, v_size_x27_606_);
v___x_620_ = v___x_588_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_size_x27_606_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_buckets_x27_608_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
else
{
lean_object* v___x_622_; lean_object* v_buckets_x27_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_627_; 
lean_inc(v_bkt_603_);
v___x_622_ = lean_box(0);
v_buckets_x27_623_ = lean_array_uset(v_buckets_586_, v___x_602_, v___x_622_);
v___x_624_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5___redArg(v_a_583_, v_b_584_, v_bkt_603_);
v___x_625_ = lean_array_uset(v_buckets_x27_623_, v___x_602_, v___x_624_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 1, v___x_625_);
v___x_627_ = v___x_588_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_size_585_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v___x_625_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__3(lean_object* v_x_630_, lean_object* v_x_631_, lean_object* v___y_632_){
_start:
{
if (!lean_is_scalar(v_x_630_))
{
lean_object* v_head_635_; lean_object* v_tail_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_647_; 
v_head_635_ = lean_ctor_get(v_x_630_, 0);
v_tail_636_ = lean_ctor_get(v_x_630_, 1);
v_isSharedCheck_647_ = !lean_is_exclusive(v_x_630_);
if (v_isSharedCheck_647_ == 0)
{
v___x_638_ = v_x_630_;
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_tail_636_);
lean_inc(v_head_635_);
lean_dec(v_x_630_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v_fst_641_; lean_object* v_snd_642_; lean_object* v___x_644_; 
v___x_640_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_head_635_, v___y_632_);
v_fst_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_fst_641_);
v_snd_642_ = lean_ctor_get(v___x_640_, 1);
lean_inc(v_snd_642_);
lean_dec_ref(v___x_640_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v_x_631_);
lean_ctor_set(v___x_638_, 0, v_fst_641_);
v___x_644_ = v___x_638_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_fst_641_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_x_631_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
v_x_630_ = v_tail_636_;
v_x_631_ = v___x_644_;
v___y_632_ = v_snd_642_;
goto _start;
}
}
}
else
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = l_List_reverse___redArg(v_x_631_);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
lean_ctor_set(v___x_634_, 1, v___y_632_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractMVars_abstractExprMVars(lean_object* v_e_651_, lean_object* v_a_652_){
_start:
{
uint8_t v___x_653_; 
v___x_653_ = l_Lean_Expr_hasMVar(v_e_651_);
if (v___x_653_ == 0)
{
lean_object* v___x_654_; 
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v_e_651_);
lean_ctor_set(v___x_654_, 1, v_a_652_);
return v___x_654_;
}
else
{
switch(lean_ptr_tag(v_e_651_))
{
case 2:
{
lean_object* v_mvarId_655_; lean_object* v_mctx_656_; lean_object* v_emap_657_; lean_object* v___x_658_; lean_object* v_userName_659_; lean_object* v_type_660_; lean_object* v_depth_661_; lean_object* v_depth_662_; uint8_t v___x_663_; 
v_mvarId_655_ = lean_ctor_get(v_e_651_, 0);
v_mctx_656_ = lean_ctor_get(v_a_652_, 2);
v_emap_657_ = lean_ctor_get(v_a_652_, 8);
lean_inc(v_mvarId_655_);
v___x_658_ = l_Lean_MetavarContext_getDecl(v_mctx_656_, v_mvarId_655_);
v_userName_659_ = lean_ctor_get(v___x_658_, 0);
lean_inc(v_userName_659_);
v_type_660_ = lean_ctor_get(v___x_658_, 2);
lean_inc_ref(v_type_660_);
v_depth_661_ = lean_ctor_get(v___x_658_, 3);
lean_inc(v_depth_661_);
lean_dec_ref(v___x_658_);
v_depth_662_ = lean_ctor_get(v_mctx_656_, 0);
v___x_663_ = lean_nat_dec_eq(v_depth_661_, v_depth_662_);
lean_dec(v_depth_661_);
if (v___x_663_ == 0)
{
lean_object* v___x_664_; 
lean_dec_ref(v_type_660_);
lean_dec(v_userName_659_);
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v_e_651_);
lean_ctor_set(v___x_664_, 1, v_a_652_);
return v___x_664_;
}
else
{
lean_object* v___x_665_; 
lean_inc(v_mvarId_655_);
v___x_665_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg(v_emap_657_, v_mvarId_655_);
if (!lean_is_scalar(v___x_665_))
{
lean_object* v_val_713_; lean_object* v___x_714_; 
lean_dec_ref(v_type_660_);
lean_dec(v_userName_659_);
lean_dec(v_mvarId_655_);
lean_dec_ref_known(v_e_651_, 1);
v_val_713_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_val_713_);
lean_dec_ref_known(v___x_665_, 1);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v_val_713_);
lean_ctor_set(v___x_714_, 1, v_a_652_);
return v___x_714_;
}
else
{
lean_object* v___x_666_; lean_object* v_fst_667_; lean_object* v_snd_668_; lean_object* v___x_669_; lean_object* v_fst_670_; lean_object* v_snd_671_; lean_object* v___x_672_; lean_object* v_fst_673_; lean_object* v_snd_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_712_; 
v___x_666_ = l_Lean_instantiateMVars___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__1(v_type_660_, v_a_652_);
v_fst_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_fst_667_);
v_snd_668_ = lean_ctor_get(v___x_666_, 1);
lean_inc(v_snd_668_);
lean_dec_ref(v___x_666_);
v___x_669_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_fst_667_, v_snd_668_);
v_fst_670_ = lean_ctor_get(v___x_669_, 0);
lean_inc(v_fst_670_);
v_snd_671_ = lean_ctor_get(v___x_669_, 1);
lean_inc(v_snd_671_);
lean_dec_ref(v___x_669_);
v___x_672_ = l_Lean_Meta_AbstractMVars_mkFreshFVarId(v_snd_671_);
v_fst_673_ = lean_ctor_get(v___x_672_, 0);
v_snd_674_ = lean_ctor_get(v___x_672_, 1);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_712_ == 0)
{
v___x_676_ = v___x_672_;
v_isShared_677_ = v_isSharedCheck_712_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_snd_674_);
lean_inc(v_fst_673_);
lean_dec(v___x_672_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_712_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_678_; lean_object* v_userName_680_; uint8_t v___x_707_; 
lean_inc(v_fst_673_);
v___x_678_ = l_Lean_mkFVar(v_fst_673_);
v___x_707_ = l_Lean_Name_isAnonymous(v_userName_659_);
if (v___x_707_ == 0)
{
v_userName_680_ = v_userName_659_;
goto v___jp_679_;
}
else
{
lean_object* v_fvars_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
lean_dec(v_userName_659_);
v_fvars_708_ = lean_ctor_get(v_snd_674_, 5);
v___x_709_ = ((lean_object*)(l_Lean_Meta_AbstractMVars_abstractExprMVars___closed__1));
v___x_710_ = lean_array_get_size(v_fvars_708_);
v___x_711_ = lean_name_append_index_after(v___x_709_, v___x_710_);
v_userName_680_ = v___x_711_;
goto v___jp_679_;
}
v___jp_679_:
{
lean_object* v_ngen_681_; lean_object* v_lctx_682_; lean_object* v_mctx_683_; lean_object* v_nextParamIdx_684_; lean_object* v_paramNames_685_; lean_object* v_fvars_686_; lean_object* v_mvars_687_; lean_object* v_lmap_688_; lean_object* v_emap_689_; uint8_t v_abstractLevels_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_706_; 
v_ngen_681_ = lean_ctor_get(v_snd_674_, 0);
v_lctx_682_ = lean_ctor_get(v_snd_674_, 1);
v_mctx_683_ = lean_ctor_get(v_snd_674_, 2);
v_nextParamIdx_684_ = lean_ctor_get(v_snd_674_, 3);
v_paramNames_685_ = lean_ctor_get(v_snd_674_, 4);
v_fvars_686_ = lean_ctor_get(v_snd_674_, 5);
v_mvars_687_ = lean_ctor_get(v_snd_674_, 6);
v_lmap_688_ = lean_ctor_get(v_snd_674_, 7);
v_emap_689_ = lean_ctor_get(v_snd_674_, 8);
v_abstractLevels_690_ = lean_ctor_get_uint8(v_snd_674_, sizeof(void*)*9);
v_isSharedCheck_706_ = !lean_is_exclusive(v_snd_674_);
if (v_isSharedCheck_706_ == 0)
{
v___x_692_ = v_snd_674_;
v_isShared_693_ = v_isSharedCheck_706_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_emap_689_);
lean_inc(v_lmap_688_);
lean_inc(v_mvars_687_);
lean_inc(v_fvars_686_);
lean_inc(v_paramNames_685_);
lean_inc(v_nextParamIdx_684_);
lean_inc(v_mctx_683_);
lean_inc(v_lctx_682_);
lean_inc(v_ngen_681_);
lean_dec(v_snd_674_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_706_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
uint8_t v___x_694_; uint8_t v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_701_; 
v___x_694_ = 0;
v___x_695_ = 0;
v___x_696_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_682_, v_fst_673_, v_userName_680_, v_fst_670_, v___x_694_, v___x_695_);
lean_inc_ref_n(v___x_678_, 2);
v___x_697_ = lean_array_push(v_fvars_686_, v___x_678_);
v___x_698_ = lean_array_push(v_mvars_687_, v_e_651_);
v___x_699_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2___redArg(v_emap_689_, v_mvarId_655_, v___x_678_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 8, v___x_699_);
lean_ctor_set(v___x_692_, 6, v___x_698_);
lean_ctor_set(v___x_692_, 5, v___x_697_);
lean_ctor_set(v___x_692_, 1, v___x_696_);
v___x_701_ = v___x_692_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_ngen_681_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_705_, 2, v_mctx_683_);
lean_ctor_set(v_reuseFailAlloc_705_, 3, v_nextParamIdx_684_);
lean_ctor_set(v_reuseFailAlloc_705_, 4, v_paramNames_685_);
lean_ctor_set(v_reuseFailAlloc_705_, 5, v___x_697_);
lean_ctor_set(v_reuseFailAlloc_705_, 6, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_705_, 7, v_lmap_688_);
lean_ctor_set(v_reuseFailAlloc_705_, 8, v___x_699_);
lean_ctor_set_uint8(v_reuseFailAlloc_705_, sizeof(void*)*9, v_abstractLevels_690_);
v___x_701_ = v_reuseFailAlloc_705_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
lean_object* v___x_703_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 1, v___x_701_);
lean_ctor_set(v___x_676_, 0, v___x_678_);
v___x_703_ = v___x_676_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_701_);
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
}
}
case 3:
{
lean_object* v_u_715_; lean_object* v___x_716_; lean_object* v_fst_717_; lean_object* v_snd_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_732_; 
v_u_715_ = lean_ctor_get(v_e_651_, 0);
lean_inc(v_u_715_);
v___x_716_ = l___private_Lean_Meta_AbstractMVars_0__Lean_Meta_AbstractMVars_abstractLevelMVars(v_u_715_, v_a_652_);
v_fst_717_ = lean_ctor_get(v___x_716_, 0);
v_snd_718_ = lean_ctor_get(v___x_716_, 1);
v_isSharedCheck_732_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_732_ == 0)
{
v___x_720_ = v___x_716_;
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_snd_718_);
lean_inc(v_fst_717_);
lean_dec(v___x_716_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
size_t v___x_722_; size_t v___x_723_; uint8_t v___x_724_; 
v___x_722_ = lean_ptr_addr(v_u_715_);
v___x_723_ = lean_ptr_addr(v_fst_717_);
v___x_724_ = lean_usize_dec_eq(v___x_722_, v___x_723_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; lean_object* v___x_727_; 
lean_dec_ref_known(v_e_651_, 1);
v___x_725_ = l_Lean_Expr_sort___override(v_fst_717_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v___x_725_);
v___x_727_ = v___x_720_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_725_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_snd_718_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
else
{
lean_object* v___x_730_; 
lean_dec(v_fst_717_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v_e_651_);
v___x_730_ = v___x_720_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_snd_718_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
}
case 4:
{
lean_object* v_declName_733_; lean_object* v_us_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v_fst_737_; lean_object* v_snd_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_750_; 
v_declName_733_ = lean_ctor_get(v_e_651_, 0);
v_us_734_ = lean_ctor_get(v_e_651_, 1);
v___x_735_ = lean_box(0);
lean_inc(v_us_734_);
v___x_736_ = l_List_mapM_loop___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__3(v_us_734_, v___x_735_, v_a_652_);
v_fst_737_ = lean_ctor_get(v___x_736_, 0);
v_snd_738_ = lean_ctor_get(v___x_736_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_736_);
if (v_isSharedCheck_750_ == 0)
{
v___x_740_ = v___x_736_;
v_isShared_741_ = v_isSharedCheck_750_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_snd_738_);
lean_inc(v_fst_737_);
lean_dec(v___x_736_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_750_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
uint8_t v___x_742_; 
v___x_742_ = l_ptrEqList___redArg(v_us_734_, v_fst_737_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_745_; 
lean_inc(v_declName_733_);
lean_dec_ref_known(v_e_651_, 2);
v___x_743_ = l_Lean_Expr_const___override(v_declName_733_, v_fst_737_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 0, v___x_743_);
v___x_745_ = v___x_740_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_snd_738_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
else
{
lean_object* v___x_748_; 
lean_dec(v_fst_737_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 0, v_e_651_);
v___x_748_ = v___x_740_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_snd_738_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
case 5:
{
lean_object* v_fn_751_; lean_object* v_arg_752_; lean_object* v___x_753_; lean_object* v_fst_754_; lean_object* v_snd_755_; lean_object* v___x_756_; lean_object* v_fst_757_; lean_object* v_snd_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_779_; 
v_fn_751_ = lean_ctor_get(v_e_651_, 0);
v_arg_752_ = lean_ctor_get(v_e_651_, 1);
lean_inc_ref(v_fn_751_);
v___x_753_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_fn_751_, v_a_652_);
v_fst_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_fst_754_);
v_snd_755_ = lean_ctor_get(v___x_753_, 1);
lean_inc(v_snd_755_);
lean_dec_ref(v___x_753_);
lean_inc_ref(v_arg_752_);
v___x_756_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_arg_752_, v_snd_755_);
v_fst_757_ = lean_ctor_get(v___x_756_, 0);
v_snd_758_ = lean_ctor_get(v___x_756_, 1);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_779_ == 0)
{
v___x_760_ = v___x_756_;
v_isShared_761_ = v_isSharedCheck_779_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_snd_758_);
lean_inc(v_fst_757_);
lean_dec(v___x_756_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_779_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
size_t v___x_762_; size_t v___x_763_; uint8_t v___x_764_; 
v___x_762_ = lean_ptr_addr(v_fn_751_);
v___x_763_ = lean_ptr_addr(v_fst_754_);
v___x_764_ = lean_usize_dec_eq(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_767_; 
lean_dec_ref_known(v_e_651_, 2);
v___x_765_ = l_Lean_Expr_app___override(v_fst_754_, v_fst_757_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_765_);
v___x_767_ = v___x_760_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_765_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_snd_758_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
else
{
size_t v___x_769_; size_t v___x_770_; uint8_t v___x_771_; 
v___x_769_ = lean_ptr_addr(v_arg_752_);
v___x_770_ = lean_ptr_addr(v_fst_757_);
v___x_771_ = lean_usize_dec_eq(v___x_769_, v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_774_; 
lean_dec_ref_known(v_e_651_, 2);
v___x_772_ = l_Lean_Expr_app___override(v_fst_754_, v_fst_757_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_772_);
v___x_774_ = v___x_760_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_snd_758_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
else
{
lean_object* v___x_777_; 
lean_dec(v_fst_757_);
lean_dec(v_fst_754_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v_e_651_);
v___x_777_ = v___x_760_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_snd_758_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
}
case 6:
{
lean_object* v_binderName_780_; lean_object* v_binderType_781_; lean_object* v_body_782_; uint8_t v_binderInfo_783_; lean_object* v___x_784_; lean_object* v_fst_785_; lean_object* v_snd_786_; lean_object* v___x_787_; lean_object* v_fst_788_; lean_object* v_snd_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_815_; 
v_binderName_780_ = lean_ctor_get(v_e_651_, 0);
v_binderType_781_ = lean_ctor_get(v_e_651_, 1);
v_body_782_ = lean_ctor_get(v_e_651_, 2);
v_binderInfo_783_ = lean_ctor_get_uint8(v_e_651_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_781_);
v___x_784_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_binderType_781_, v_a_652_);
v_fst_785_ = lean_ctor_get(v___x_784_, 0);
lean_inc(v_fst_785_);
v_snd_786_ = lean_ctor_get(v___x_784_, 1);
lean_inc(v_snd_786_);
lean_dec_ref(v___x_784_);
lean_inc_ref(v_body_782_);
v___x_787_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_body_782_, v_snd_786_);
v_fst_788_ = lean_ctor_get(v___x_787_, 0);
v_snd_789_ = lean_ctor_get(v___x_787_, 1);
v_isSharedCheck_815_ = !lean_is_exclusive(v___x_787_);
if (v_isSharedCheck_815_ == 0)
{
v___x_791_ = v___x_787_;
v_isShared_792_ = v_isSharedCheck_815_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_snd_789_);
lean_inc(v_fst_788_);
lean_dec(v___x_787_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_815_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
size_t v___x_793_; size_t v___x_794_; uint8_t v___x_795_; 
v___x_793_ = lean_ptr_addr(v_binderType_781_);
v___x_794_ = lean_ptr_addr(v_fst_785_);
v___x_795_ = lean_usize_dec_eq(v___x_793_, v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_798_; 
lean_inc(v_binderName_780_);
lean_dec_ref_known(v_e_651_, 3);
v___x_796_ = l_Lean_Expr_lam___override(v_binderName_780_, v_fst_785_, v_fst_788_, v_binderInfo_783_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v___x_796_);
v___x_798_ = v___x_791_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_snd_789_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
else
{
size_t v___x_800_; size_t v___x_801_; uint8_t v___x_802_; 
v___x_800_ = lean_ptr_addr(v_body_782_);
v___x_801_ = lean_ptr_addr(v_fst_788_);
v___x_802_ = lean_usize_dec_eq(v___x_800_, v___x_801_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_805_; 
lean_inc(v_binderName_780_);
lean_dec_ref_known(v_e_651_, 3);
v___x_803_ = l_Lean_Expr_lam___override(v_binderName_780_, v_fst_785_, v_fst_788_, v_binderInfo_783_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v___x_803_);
v___x_805_ = v___x_791_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_snd_789_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
else
{
uint8_t v___x_807_; 
v___x_807_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_783_, v_binderInfo_783_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_810_; 
lean_inc(v_binderName_780_);
lean_dec_ref_known(v_e_651_, 3);
v___x_808_ = l_Lean_Expr_lam___override(v_binderName_780_, v_fst_785_, v_fst_788_, v_binderInfo_783_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v___x_808_);
v___x_810_ = v___x_791_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_snd_789_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
else
{
lean_object* v___x_813_; 
lean_dec(v_fst_788_);
lean_dec(v_fst_785_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v_e_651_);
v___x_813_ = v___x_791_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v_snd_789_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
}
}
}
}
case 7:
{
lean_object* v_binderName_816_; lean_object* v_binderType_817_; lean_object* v_body_818_; uint8_t v_binderInfo_819_; lean_object* v___x_820_; lean_object* v_fst_821_; lean_object* v_snd_822_; lean_object* v___x_823_; lean_object* v_fst_824_; lean_object* v_snd_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_851_; 
v_binderName_816_ = lean_ctor_get(v_e_651_, 0);
v_binderType_817_ = lean_ctor_get(v_e_651_, 1);
v_body_818_ = lean_ctor_get(v_e_651_, 2);
v_binderInfo_819_ = lean_ctor_get_uint8(v_e_651_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_817_);
v___x_820_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_binderType_817_, v_a_652_);
v_fst_821_ = lean_ctor_get(v___x_820_, 0);
lean_inc(v_fst_821_);
v_snd_822_ = lean_ctor_get(v___x_820_, 1);
lean_inc(v_snd_822_);
lean_dec_ref(v___x_820_);
lean_inc_ref(v_body_818_);
v___x_823_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_body_818_, v_snd_822_);
v_fst_824_ = lean_ctor_get(v___x_823_, 0);
v_snd_825_ = lean_ctor_get(v___x_823_, 1);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_823_);
if (v_isSharedCheck_851_ == 0)
{
v___x_827_ = v___x_823_;
v_isShared_828_ = v_isSharedCheck_851_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_snd_825_);
lean_inc(v_fst_824_);
lean_dec(v___x_823_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_851_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
size_t v___x_829_; size_t v___x_830_; uint8_t v___x_831_; 
v___x_829_ = lean_ptr_addr(v_binderType_817_);
v___x_830_ = lean_ptr_addr(v_fst_821_);
v___x_831_ = lean_usize_dec_eq(v___x_829_, v___x_830_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; lean_object* v___x_834_; 
lean_inc(v_binderName_816_);
lean_dec_ref_known(v_e_651_, 3);
v___x_832_ = l_Lean_Expr_forallE___override(v_binderName_816_, v_fst_821_, v_fst_824_, v_binderInfo_819_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v___x_832_);
v___x_834_ = v___x_827_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_snd_825_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
else
{
size_t v___x_836_; size_t v___x_837_; uint8_t v___x_838_; 
v___x_836_ = lean_ptr_addr(v_body_818_);
v___x_837_ = lean_ptr_addr(v_fst_824_);
v___x_838_ = lean_usize_dec_eq(v___x_836_, v___x_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_841_; 
lean_inc(v_binderName_816_);
lean_dec_ref_known(v_e_651_, 3);
v___x_839_ = l_Lean_Expr_forallE___override(v_binderName_816_, v_fst_821_, v_fst_824_, v_binderInfo_819_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v___x_839_);
v___x_841_ = v___x_827_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_snd_825_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
else
{
uint8_t v___x_843_; 
v___x_843_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_819_, v_binderInfo_819_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; lean_object* v___x_846_; 
lean_inc(v_binderName_816_);
lean_dec_ref_known(v_e_651_, 3);
v___x_844_ = l_Lean_Expr_forallE___override(v_binderName_816_, v_fst_821_, v_fst_824_, v_binderInfo_819_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v___x_844_);
v___x_846_ = v___x_827_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_snd_825_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
else
{
lean_object* v___x_849_; 
lean_dec(v_fst_824_);
lean_dec(v_fst_821_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v_e_651_);
v___x_849_ = v___x_827_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_snd_825_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
return v___x_849_;
}
}
}
}
}
}
case 8:
{
lean_object* v_declName_852_; lean_object* v_type_853_; lean_object* v_value_854_; lean_object* v_body_855_; uint8_t v_nondep_856_; lean_object* v___x_857_; lean_object* v_fst_858_; lean_object* v_snd_859_; lean_object* v___x_860_; lean_object* v_fst_861_; lean_object* v_snd_862_; lean_object* v___x_863_; lean_object* v_fst_864_; lean_object* v_snd_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_893_; 
v_declName_852_ = lean_ctor_get(v_e_651_, 0);
v_type_853_ = lean_ctor_get(v_e_651_, 1);
v_value_854_ = lean_ctor_get(v_e_651_, 2);
v_body_855_ = lean_ctor_get(v_e_651_, 3);
v_nondep_856_ = lean_ctor_get_uint8(v_e_651_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_853_);
v___x_857_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_type_853_, v_a_652_);
v_fst_858_ = lean_ctor_get(v___x_857_, 0);
lean_inc(v_fst_858_);
v_snd_859_ = lean_ctor_get(v___x_857_, 1);
lean_inc(v_snd_859_);
lean_dec_ref(v___x_857_);
lean_inc_ref(v_value_854_);
v___x_860_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_value_854_, v_snd_859_);
v_fst_861_ = lean_ctor_get(v___x_860_, 0);
lean_inc(v_fst_861_);
v_snd_862_ = lean_ctor_get(v___x_860_, 1);
lean_inc(v_snd_862_);
lean_dec_ref(v___x_860_);
lean_inc_ref(v_body_855_);
v___x_863_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_body_855_, v_snd_862_);
v_fst_864_ = lean_ctor_get(v___x_863_, 0);
v_snd_865_ = lean_ctor_get(v___x_863_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_863_);
if (v_isSharedCheck_893_ == 0)
{
v___x_867_ = v___x_863_;
v_isShared_868_ = v_isSharedCheck_893_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_snd_865_);
lean_inc(v_fst_864_);
lean_dec(v___x_863_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_893_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
size_t v___x_869_; size_t v___x_870_; uint8_t v___x_871_; 
v___x_869_ = lean_ptr_addr(v_type_853_);
v___x_870_ = lean_ptr_addr(v_fst_858_);
v___x_871_ = lean_usize_dec_eq(v___x_869_, v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; lean_object* v___x_874_; 
lean_inc(v_declName_852_);
lean_dec_ref_known(v_e_651_, 4);
v___x_872_ = l_Lean_Expr_letE___override(v_declName_852_, v_fst_858_, v_fst_861_, v_fst_864_, v_nondep_856_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v___x_872_);
v___x_874_ = v___x_867_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_snd_865_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
else
{
size_t v___x_876_; size_t v___x_877_; uint8_t v___x_878_; 
v___x_876_ = lean_ptr_addr(v_value_854_);
v___x_877_ = lean_ptr_addr(v_fst_861_);
v___x_878_ = lean_usize_dec_eq(v___x_876_, v___x_877_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; lean_object* v___x_881_; 
lean_inc(v_declName_852_);
lean_dec_ref_known(v_e_651_, 4);
v___x_879_ = l_Lean_Expr_letE___override(v_declName_852_, v_fst_858_, v_fst_861_, v_fst_864_, v_nondep_856_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v___x_879_);
v___x_881_ = v___x_867_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_879_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_snd_865_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
else
{
size_t v___x_883_; size_t v___x_884_; uint8_t v___x_885_; 
v___x_883_ = lean_ptr_addr(v_body_855_);
v___x_884_ = lean_ptr_addr(v_fst_864_);
v___x_885_ = lean_usize_dec_eq(v___x_883_, v___x_884_);
if (v___x_885_ == 0)
{
lean_object* v___x_886_; lean_object* v___x_888_; 
lean_inc(v_declName_852_);
lean_dec_ref_known(v_e_651_, 4);
v___x_886_ = l_Lean_Expr_letE___override(v_declName_852_, v_fst_858_, v_fst_861_, v_fst_864_, v_nondep_856_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v___x_886_);
v___x_888_ = v___x_867_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_snd_865_);
v___x_888_ = v_reuseFailAlloc_889_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
return v___x_888_;
}
}
else
{
lean_object* v___x_891_; 
lean_dec(v_fst_864_);
lean_dec(v_fst_861_);
lean_dec(v_fst_858_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v_e_651_);
v___x_891_ = v___x_867_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_snd_865_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
}
}
case 10:
{
lean_object* v_data_894_; lean_object* v_expr_895_; lean_object* v___x_896_; lean_object* v_fst_897_; lean_object* v_snd_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_912_; 
v_data_894_ = lean_ctor_get(v_e_651_, 0);
v_expr_895_ = lean_ctor_get(v_e_651_, 1);
lean_inc_ref(v_expr_895_);
v___x_896_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_expr_895_, v_a_652_);
v_fst_897_ = lean_ctor_get(v___x_896_, 0);
v_snd_898_ = lean_ctor_get(v___x_896_, 1);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_896_);
if (v_isSharedCheck_912_ == 0)
{
v___x_900_ = v___x_896_;
v_isShared_901_ = v_isSharedCheck_912_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_snd_898_);
lean_inc(v_fst_897_);
lean_dec(v___x_896_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_912_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
size_t v___x_902_; size_t v___x_903_; uint8_t v___x_904_; 
v___x_902_ = lean_ptr_addr(v_expr_895_);
v___x_903_ = lean_ptr_addr(v_fst_897_);
v___x_904_ = lean_usize_dec_eq(v___x_902_, v___x_903_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_907_; 
lean_inc(v_data_894_);
lean_dec_ref_known(v_e_651_, 2);
v___x_905_ = l_Lean_Expr_mdata___override(v_data_894_, v_fst_897_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 0, v___x_905_);
v___x_907_ = v___x_900_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_snd_898_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
else
{
lean_object* v___x_910_; 
lean_dec(v_fst_897_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 0, v_e_651_);
v___x_910_ = v___x_900_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v_snd_898_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
case 11:
{
lean_object* v_typeName_913_; lean_object* v_idx_914_; lean_object* v_struct_915_; lean_object* v___x_916_; lean_object* v_fst_917_; lean_object* v_snd_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_932_; 
v_typeName_913_ = lean_ctor_get(v_e_651_, 0);
v_idx_914_ = lean_ctor_get(v_e_651_, 1);
v_struct_915_ = lean_ctor_get(v_e_651_, 2);
lean_inc_ref(v_struct_915_);
v___x_916_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_struct_915_, v_a_652_);
v_fst_917_ = lean_ctor_get(v___x_916_, 0);
v_snd_918_ = lean_ctor_get(v___x_916_, 1);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_932_ == 0)
{
v___x_920_ = v___x_916_;
v_isShared_921_ = v_isSharedCheck_932_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_snd_918_);
lean_inc(v_fst_917_);
lean_dec(v___x_916_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_932_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
size_t v___x_922_; size_t v___x_923_; uint8_t v___x_924_; 
v___x_922_ = lean_ptr_addr(v_struct_915_);
v___x_923_ = lean_ptr_addr(v_fst_917_);
v___x_924_ = lean_usize_dec_eq(v___x_922_, v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_927_; 
lean_inc(v_idx_914_);
lean_inc(v_typeName_913_);
lean_dec_ref_known(v_e_651_, 3);
v___x_925_ = l_Lean_Expr_proj___override(v_typeName_913_, v_idx_914_, v_fst_917_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_925_);
v___x_927_ = v___x_920_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_snd_918_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
else
{
lean_object* v___x_930_; 
lean_dec(v_fst_917_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v_e_651_);
v___x_930_ = v___x_920_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_e_651_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_snd_918_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
default: 
{
lean_object* v___x_933_; 
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v_e_651_);
lean_ctor_set(v___x_933_, 1, v_a_652_);
return v___x_933_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0(lean_object* v_00_u03b2_934_, lean_object* v_m_935_, lean_object* v_a_936_){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___redArg(v_m_935_, v_a_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0___boxed(lean_object* v_00_u03b2_938_, lean_object* v_m_939_, lean_object* v_a_940_){
_start:
{
lean_object* v_res_941_; 
v_res_941_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0(v_00_u03b2_938_, v_m_939_, v_a_940_);
lean_dec(v_a_940_);
lean_dec_ref(v_m_939_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2(lean_object* v_00_u03b2_942_, lean_object* v_m_943_, lean_object* v_a_944_, lean_object* v_b_945_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2___redArg(v_m_943_, v_a_944_, v_b_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0(lean_object* v_00_u03b2_947_, lean_object* v_a_948_, lean_object* v_x_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___redArg(v_a_948_, v_x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_951_, lean_object* v_a_952_, lean_object* v_x_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__0_spec__0(v_00_u03b2_951_, v_a_952_, v_x_953_);
lean_dec(v_x_953_);
lean_dec(v_a_952_);
return v_res_954_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3(lean_object* v_00_u03b2_955_, lean_object* v_a_956_, lean_object* v_x_957_){
_start:
{
uint8_t v___x_958_; 
v___x_958_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___redArg(v_a_956_, v_x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3___boxed(lean_object* v_00_u03b2_959_, lean_object* v_a_960_, lean_object* v_x_961_){
_start:
{
uint8_t v_res_962_; lean_object* v_r_963_; 
v_res_962_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__3(v_00_u03b2_959_, v_a_960_, v_x_961_);
lean_dec(v_x_961_);
lean_dec(v_a_960_);
v_r_963_ = lean_box(v_res_962_);
return v_r_963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4(lean_object* v_00_u03b2_964_, lean_object* v_data_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4___redArg(v_data_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5(lean_object* v_00_u03b2_967_, lean_object* v_a_968_, lean_object* v_b_969_, lean_object* v_x_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__5___redArg(v_a_968_, v_b_969_, v_x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_972_, lean_object* v_i_973_, lean_object* v_source_974_, lean_object* v_target_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5___redArg(v_i_973_, v_source_974_, v_target_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7(lean_object* v_00_u03b2_977_, lean_object* v_x_978_, lean_object* v_x_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractMVars_abstractExprMVars_spec__2_spec__4_spec__5_spec__7___redArg(v_x_978_, v_x_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg(lean_object* v_e_981_, lean_object* v___y_982_){
_start:
{
uint8_t v___x_984_; 
v___x_984_ = l_Lean_Expr_hasMVar(v_e_981_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; 
v___x_985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_985_, 0, v_e_981_);
return v___x_985_;
}
else
{
lean_object* v___x_986_; lean_object* v_mctx_987_; lean_object* v___x_988_; lean_object* v_fst_989_; lean_object* v_snd_990_; lean_object* v___x_991_; lean_object* v_cache_992_; lean_object* v_zetaDeltaFVarIds_993_; lean_object* v_postponed_994_; lean_object* v_diag_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1004_; 
v___x_986_ = lean_st_ref_get(v___y_982_);
v_mctx_987_ = lean_ctor_get(v___x_986_, 0);
lean_inc_ref(v_mctx_987_);
lean_dec(v___x_986_);
v___x_988_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_981_, v_mctx_987_);
v_fst_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc(v_fst_989_);
v_snd_990_ = lean_ctor_get(v___x_988_, 1);
lean_inc(v_snd_990_);
lean_dec_ref(v___x_988_);
v___x_991_ = lean_st_ref_take(v___y_982_);
v_cache_992_ = lean_ctor_get(v___x_991_, 1);
v_zetaDeltaFVarIds_993_ = lean_ctor_get(v___x_991_, 2);
v_postponed_994_ = lean_ctor_get(v___x_991_, 3);
v_diag_995_ = lean_ctor_get(v___x_991_, 4);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_991_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v___x_991_, 0);
lean_dec(v_unused_1005_);
v___x_997_ = v___x_991_;
v_isShared_998_ = v_isSharedCheck_1004_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_diag_995_);
lean_inc(v_postponed_994_);
lean_inc(v_zetaDeltaFVarIds_993_);
lean_inc(v_cache_992_);
lean_dec(v___x_991_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1004_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v___x_1000_; 
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v_snd_990_);
v___x_1000_ = v___x_997_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_snd_990_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_cache_992_);
lean_ctor_set(v_reuseFailAlloc_1003_, 2, v_zetaDeltaFVarIds_993_);
lean_ctor_set(v_reuseFailAlloc_1003_, 3, v_postponed_994_);
lean_ctor_set(v_reuseFailAlloc_1003_, 4, v_diag_995_);
v___x_1000_ = v_reuseFailAlloc_1003_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_st_ref_put(v___y_982_, v___x_1000_);
v___x_1002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1002_, 0, v_fst_989_);
return v___x_1002_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg___boxed(lean_object* v_e_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg(v_e_1006_, v___y_1007_);
lean_dec(v___y_1007_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0(lean_object* v_e_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg(v_e_1010_, v___y_1012_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___boxed(lean_object* v_e_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0(v_e_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1023_;
}
}
static lean_object* _init_l_Lean_Meta_abstractMVars___closed__1(void){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1026_ = lean_box(0);
v___x_1027_ = lean_unsigned_to_nat(16u);
v___x_1028_ = lean_mk_array(v___x_1027_, v___x_1026_);
return v___x_1028_;
}
}
static lean_object* _init_l_Lean_Meta_abstractMVars___closed__2(void){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1029_ = lean_obj_once(&l_Lean_Meta_abstractMVars___closed__1, &l_Lean_Meta_abstractMVars___closed__1_once, _init_l_Lean_Meta_abstractMVars___closed__1);
v___x_1030_ = lean_unsigned_to_nat(0u);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
lean_ctor_set(v___x_1031_, 1, v___x_1029_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractMVars(lean_object* v_e_1032_, uint8_t v_levels_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v___x_1039_; lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1102_; 
v___x_1039_ = l_Lean_instantiateMVars___at___00Lean_Meta_abstractMVars_spec__0___redArg(v_e_1032_, v_a_1035_);
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1042_ = v___x_1039_;
v_isShared_1043_ = v_isSharedCheck_1102_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_1039_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1102_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v_mctx_1045_; lean_object* v_lctx_1046_; lean_object* v___x_1047_; lean_object* v_ngen_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v_snd_1054_; lean_object* v_fst_1055_; lean_object* v_ngen_1056_; lean_object* v_lctx_1057_; lean_object* v_mctx_1058_; lean_object* v_paramNames_1059_; lean_object* v_fvars_1060_; lean_object* v_mvars_1061_; lean_object* v___x_1062_; lean_object* v_env_1063_; lean_object* v_nextMacroScope_1064_; lean_object* v_auxDeclNGen_1065_; lean_object* v_traceState_1066_; lean_object* v_cache_1067_; lean_object* v_recordedDeps_1068_; lean_object* v_messages_1069_; lean_object* v_infoState_1070_; lean_object* v_snapshotTasks_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1100_; 
v___x_1044_ = lean_st_ref_get(v_a_1035_);
v_mctx_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc_ref(v_mctx_1045_);
lean_dec(v___x_1044_);
v_lctx_1046_ = lean_ctor_get(v_a_1034_, 2);
v___x_1047_ = lean_st_ref_get(v_a_1037_);
v_ngen_1048_ = lean_ctor_get(v___x_1047_, 2);
lean_inc_ref(v_ngen_1048_);
lean_dec(v___x_1047_);
v___x_1049_ = lean_unsigned_to_nat(0u);
v___x_1050_ = ((lean_object*)(l_Lean_Meta_abstractMVars___closed__0));
v___x_1051_ = lean_obj_once(&l_Lean_Meta_abstractMVars___closed__2, &l_Lean_Meta_abstractMVars___closed__2_once, _init_l_Lean_Meta_abstractMVars___closed__2);
lean_inc_ref(v_lctx_1046_);
v___x_1052_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1052_, 0, v_ngen_1048_);
lean_ctor_set(v___x_1052_, 1, v_lctx_1046_);
lean_ctor_set(v___x_1052_, 2, v_mctx_1045_);
lean_ctor_set(v___x_1052_, 3, v___x_1049_);
lean_ctor_set(v___x_1052_, 4, v___x_1050_);
lean_ctor_set(v___x_1052_, 5, v___x_1050_);
lean_ctor_set(v___x_1052_, 6, v___x_1050_);
lean_ctor_set(v___x_1052_, 7, v___x_1051_);
lean_ctor_set(v___x_1052_, 8, v___x_1051_);
lean_ctor_set_uint8(v___x_1052_, sizeof(void*)*9, v_levels_1033_);
v___x_1053_ = l_Lean_Meta_AbstractMVars_abstractExprMVars(v_a_1040_, v___x_1052_);
v_snd_1054_ = lean_ctor_get(v___x_1053_, 1);
lean_inc(v_snd_1054_);
v_fst_1055_ = lean_ctor_get(v___x_1053_, 0);
lean_inc(v_fst_1055_);
lean_dec_ref(v___x_1053_);
v_ngen_1056_ = lean_ctor_get(v_snd_1054_, 0);
lean_inc_ref(v_ngen_1056_);
v_lctx_1057_ = lean_ctor_get(v_snd_1054_, 1);
lean_inc_ref(v_lctx_1057_);
v_mctx_1058_ = lean_ctor_get(v_snd_1054_, 2);
lean_inc_ref(v_mctx_1058_);
v_paramNames_1059_ = lean_ctor_get(v_snd_1054_, 4);
lean_inc_ref(v_paramNames_1059_);
v_fvars_1060_ = lean_ctor_get(v_snd_1054_, 5);
lean_inc_ref(v_fvars_1060_);
v_mvars_1061_ = lean_ctor_get(v_snd_1054_, 6);
lean_inc_ref(v_mvars_1061_);
lean_dec(v_snd_1054_);
v___x_1062_ = lean_st_ref_take(v_a_1037_);
v_env_1063_ = lean_ctor_get(v___x_1062_, 0);
v_nextMacroScope_1064_ = lean_ctor_get(v___x_1062_, 1);
v_auxDeclNGen_1065_ = lean_ctor_get(v___x_1062_, 3);
v_traceState_1066_ = lean_ctor_get(v___x_1062_, 4);
v_cache_1067_ = lean_ctor_get(v___x_1062_, 5);
v_recordedDeps_1068_ = lean_ctor_get(v___x_1062_, 6);
v_messages_1069_ = lean_ctor_get(v___x_1062_, 7);
v_infoState_1070_ = lean_ctor_get(v___x_1062_, 8);
v_snapshotTasks_1071_ = lean_ctor_get(v___x_1062_, 9);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___x_1062_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v___x_1062_, 2);
lean_dec(v_unused_1101_);
v___x_1073_ = v___x_1062_;
v_isShared_1074_ = v_isSharedCheck_1100_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_snapshotTasks_1071_);
lean_inc(v_infoState_1070_);
lean_inc(v_messages_1069_);
lean_inc(v_recordedDeps_1068_);
lean_inc(v_cache_1067_);
lean_inc(v_traceState_1066_);
lean_inc(v_auxDeclNGen_1065_);
lean_inc(v_nextMacroScope_1064_);
lean_inc(v_env_1063_);
lean_dec(v___x_1062_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1100_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v___x_1076_; 
if (v_isShared_1074_ == 0)
{
lean_ctor_set(v___x_1073_, 2, v_ngen_1056_);
v___x_1076_ = v___x_1073_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_env_1063_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_nextMacroScope_1064_);
lean_ctor_set(v_reuseFailAlloc_1099_, 2, v_ngen_1056_);
lean_ctor_set(v_reuseFailAlloc_1099_, 3, v_auxDeclNGen_1065_);
lean_ctor_set(v_reuseFailAlloc_1099_, 4, v_traceState_1066_);
lean_ctor_set(v_reuseFailAlloc_1099_, 5, v_cache_1067_);
lean_ctor_set(v_reuseFailAlloc_1099_, 6, v_recordedDeps_1068_);
lean_ctor_set(v_reuseFailAlloc_1099_, 7, v_messages_1069_);
lean_ctor_set(v_reuseFailAlloc_1099_, 8, v_infoState_1070_);
lean_ctor_set(v_reuseFailAlloc_1099_, 9, v_snapshotTasks_1071_);
v___x_1076_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v_cache_1079_; lean_object* v_zetaDeltaFVarIds_1080_; lean_object* v_postponed_1081_; lean_object* v_diag_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1097_; 
v___x_1077_ = lean_st_ref_put(v_a_1037_, v___x_1076_);
v___x_1078_ = lean_st_ref_take(v_a_1035_);
v_cache_1079_ = lean_ctor_get(v___x_1078_, 1);
v_zetaDeltaFVarIds_1080_ = lean_ctor_get(v___x_1078_, 2);
v_postponed_1081_ = lean_ctor_get(v___x_1078_, 3);
v_diag_1082_ = lean_ctor_get(v___x_1078_, 4);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1078_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v___x_1078_, 0);
lean_dec(v_unused_1098_);
v___x_1084_ = v___x_1078_;
v_isShared_1085_ = v_isSharedCheck_1097_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_diag_1082_);
lean_inc(v_postponed_1081_);
lean_inc(v_zetaDeltaFVarIds_1080_);
lean_inc(v_cache_1079_);
lean_dec(v___x_1078_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1097_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 0, v_mctx_1058_);
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_mctx_1058_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v_cache_1079_);
lean_ctor_set(v_reuseFailAlloc_1096_, 2, v_zetaDeltaFVarIds_1080_);
lean_ctor_set(v_reuseFailAlloc_1096_, 3, v_postponed_1081_);
lean_ctor_set(v_reuseFailAlloc_1096_, 4, v_diag_1082_);
v___x_1087_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; uint8_t v___x_1089_; uint8_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1088_ = lean_st_ref_put(v_a_1035_, v___x_1087_);
v___x_1089_ = 1;
v___x_1090_ = 0;
v___x_1091_ = l_Lean_LocalContext_mkLambda(v_lctx_1057_, v_fvars_1060_, v_fst_1055_, v___x_1089_, v___x_1090_);
lean_dec(v_fst_1055_);
lean_dec_ref(v_fvars_1060_);
lean_dec_ref(v_lctx_1057_);
v___x_1092_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1092_, 0, v_paramNames_1059_);
lean_ctor_set(v___x_1092_, 1, v_mvars_1061_);
lean_ctor_set(v___x_1092_, 2, v___x_1091_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1092_);
v___x_1094_ = v___x_1042_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractMVars___boxed(lean_object* v_e_1103_, lean_object* v_levels_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_){
_start:
{
uint8_t v_levels_boxed_1110_; lean_object* v_res_1111_; 
v_levels_boxed_1110_ = lean_unbox(v_levels_1104_);
v_res_1111_ = l_Lean_Meta_abstractMVars(v_e_1103_, v_levels_boxed_1110_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_);
lean_dec(v_a_1108_);
lean_dec_ref(v_a_1107_);
lean_dec(v_a_1106_);
lean_dec_ref(v_a_1105_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0(size_t v_sz_1112_, size_t v_i_1113_, lean_object* v_bs_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
uint8_t v___x_1120_; 
v___x_1120_ = lean_usize_dec_lt(v_i_1113_, v_sz_1112_);
if (v___x_1120_ == 0)
{
lean_object* v___x_1121_; 
v___x_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1121_, 0, v_bs_1114_);
return v___x_1121_;
}
else
{
lean_object* v___x_1122_; lean_object* v_bs_x27_1123_; lean_object* v___x_1124_; 
v___x_1122_ = lean_unsigned_to_nat(0u);
v_bs_x27_1123_ = lean_array_uset(v_bs_1114_, v_i_1113_, v___x_1122_);
v___x_1124_ = l_Lean_Meta_mkFreshLevelMVar(v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
if (lean_ptr_tag(v___x_1124_) == 0)
{
lean_object* v_a_1125_; size_t v___x_1126_; size_t v___x_1127_; lean_object* v___x_1128_; 
v_a_1125_ = lean_ctor_get(v___x_1124_, 0);
lean_inc(v_a_1125_);
lean_dec_ref_known(v___x_1124_, 1);
v___x_1126_ = ((size_t)1ULL);
v___x_1127_ = lean_usize_add(v_i_1113_, v___x_1126_);
v___x_1128_ = lean_array_uset(v_bs_x27_1123_, v_i_1113_, v_a_1125_);
v_i_1113_ = v___x_1127_;
v_bs_1114_ = v___x_1128_;
goto _start;
}
else
{
lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1137_; 
lean_dec_ref(v_bs_x27_1123_);
v_a_1130_ = lean_ctor_get(v___x_1124_, 0);
v_isSharedCheck_1137_ = !lean_is_exclusive(v___x_1124_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1132_ = v___x_1124_;
v_isShared_1133_ = v_isSharedCheck_1137_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_dec(v___x_1124_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1137_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1135_; 
if (v_isShared_1133_ == 0)
{
v___x_1135_ = v___x_1132_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_a_1130_);
v___x_1135_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
return v___x_1135_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0___boxed(lean_object* v_sz_1138_, lean_object* v_i_1139_, lean_object* v_bs_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
size_t v_sz_boxed_1146_; size_t v_i_boxed_1147_; lean_object* v_res_1148_; 
v_sz_boxed_1146_ = lean_unbox_usize(v_sz_1138_);
lean_dec(v_sz_1138_);
v_i_boxed_1147_ = lean_unbox_usize(v_i_1139_);
lean_dec(v_i_1139_);
v_res_1148_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0(v_sz_boxed_1146_, v_i_boxed_1147_, v_bs_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_openAbstractMVarsResult(lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v_paramNames_1155_; lean_object* v_expr_1156_; size_t v_sz_1157_; size_t v___x_1158_; lean_object* v___x_1159_; 
v_paramNames_1155_ = lean_ctor_get(v_a_1149_, 0);
v_expr_1156_ = lean_ctor_get(v_a_1149_, 2);
v_sz_1157_ = lean_array_size(v_paramNames_1155_);
v___x_1158_ = ((size_t)0ULL);
lean_inc_ref(v_paramNames_1155_);
v___x_1159_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_openAbstractMVarsResult_spec__0(v_sz_1157_, v___x_1158_, v_paramNames_1155_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
if (lean_ptr_tag(v___x_1159_) == 0)
{
lean_object* v_a_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v_a_1160_ = lean_ctor_get(v___x_1159_, 0);
lean_inc(v_a_1160_);
lean_dec_ref_known(v___x_1159_, 1);
lean_inc_ref(v_paramNames_1155_);
v___x_1161_ = l_Lean_Expr_instantiateLevelParamsArray(v_expr_1156_, v_paramNames_1155_, v_a_1160_);
v___x_1162_ = l_Lean_Meta_AbstractMVarsResult_numMVars(v_a_1149_);
lean_dec_ref(v_a_1149_);
v___x_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
v___x_1164_ = l_Lean_Meta_lambdaMetaTelescope(v___x_1161_, v___x_1163_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
lean_dec_ref_known(v___x_1163_, 1);
lean_dec_ref(v___x_1161_);
return v___x_1164_;
}
else
{
lean_object* v_a_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1172_; 
lean_dec_ref(v_a_1149_);
v_a_1165_ = lean_ctor_get(v___x_1159_, 0);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1167_ = v___x_1159_;
v_isShared_1168_ = v_isSharedCheck_1172_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_a_1165_);
lean_dec(v___x_1159_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1172_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
lean_object* v___x_1170_; 
if (v_isShared_1168_ == 0)
{
v___x_1170_ = v___x_1167_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v_a_1165_);
v___x_1170_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
return v___x_1170_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_openAbstractMVarsResult___boxed(lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l_Lean_Meta_openAbstractMVarsResult(v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_);
lean_dec(v_a_1177_);
lean_dec_ref(v_a_1176_);
lean_dec(v_a_1175_);
lean_dec_ref(v_a_1174_);
return v_res_1179_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_AbstractMVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_AbstractMVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_AbstractMVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AbstractMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_AbstractMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_AbstractMVars(builtin);
}
#ifdef __cplusplus
}
#endif
