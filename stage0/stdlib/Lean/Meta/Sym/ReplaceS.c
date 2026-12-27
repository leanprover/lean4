// Lean compiler output
// Module: Lean.Meta.Sym.ReplaceS
// Imports: public import Lean.Meta.Sym.AlphaShareBuilder import Init.Omega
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
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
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
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_instHashableProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instBEqProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM;
lean_object* l_StateT_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableProd___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__1_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__2_value)} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__8_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__3_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__4_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__5_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__1_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__2_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__7_value),((lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__24 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__24_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_replaceS_x27___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_replaceS_x27___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_replaceS_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_replaceS_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_replaceS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_replaceS___closed__0;
static const lean_string_object l_Lean_Meta_Sym_replaceS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_replaceS___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_replaceS___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_replaceS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l_Lean_Meta_Sym_replaceS___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_replaceS___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_replaceS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_replaceS___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; lean_object* v_fst_6_; lean_object* v_snd_7_; lean_object* v_fst_8_; lean_object* v_snd_9_; size_t v___x_10_; size_t v___x_11_; uint8_t v___x_12_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v_fst_6_ = lean_ctor_get(v_key_4_, 0);
v_snd_7_ = lean_ctor_get(v_key_4_, 1);
v_fst_8_ = lean_ctor_get(v_a_1_, 0);
v_snd_9_ = lean_ctor_get(v_a_1_, 1);
v___x_10_ = lean_ptr_addr(v_fst_6_);
v___x_11_ = lean_ptr_addr(v_fst_8_);
v___x_12_ = lean_usize_dec_eq(v___x_10_, v___x_11_);
if (v___x_12_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = lean_nat_dec_eq(v_snd_7_, v_snd_9_);
if (v___x_14_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_14_;
}
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object* v_a_16_, lean_object* v_x_17_){
_start:
{
uint8_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_16_, v_x_17_);
lean_dec(v_x_17_);
lean_dec_ref(v_a_16_);
v_r_19_ = lean_box(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_20_, lean_object* v_x_21_){
_start:
{
if (!lean_is_scalar(v_x_21_))
{
lean_object* v_key_22_; lean_object* v_value_23_; lean_object* v_tail_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_54_; 
v_key_22_ = lean_ctor_get(v_x_21_, 0);
v_value_23_ = lean_ctor_get(v_x_21_, 1);
v_tail_24_ = lean_ctor_get(v_x_21_, 2);
v_isSharedCheck_54_ = !lean_is_exclusive(v_x_21_);
if (v_isSharedCheck_54_ == 0)
{
v___x_26_ = v_x_21_;
v_isShared_27_ = v_isSharedCheck_54_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_tail_24_);
lean_inc(v_value_23_);
lean_inc(v_key_22_);
lean_dec(v_x_21_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_54_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v_fst_28_; lean_object* v_snd_29_; lean_object* v___x_30_; size_t v___x_31_; size_t v___x_32_; size_t v___x_33_; uint64_t v___x_34_; uint64_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; uint64_t v_fold_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; size_t v___x_43_; size_t v___x_44_; size_t v___x_45_; size_t v___x_46_; size_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_50_; 
v_fst_28_ = lean_ctor_get(v_key_22_, 0);
v_snd_29_ = lean_ctor_get(v_key_22_, 1);
v___x_30_ = lean_array_get_size(v_x_20_);
v___x_31_ = lean_ptr_addr(v_fst_28_);
v___x_32_ = ((size_t)3ULL);
v___x_33_ = lean_usize_shift_right(v___x_31_, v___x_32_);
v___x_34_ = lean_usize_to_uint64(v___x_33_);
v___x_35_ = lean_uint64_of_nat(v_snd_29_);
v___x_36_ = lean_uint64_mix_hash(v___x_34_, v___x_35_);
v___x_37_ = 32ULL;
v___x_38_ = lean_uint64_shift_right(v___x_36_, v___x_37_);
v_fold_39_ = lean_uint64_xor(v___x_36_, v___x_38_);
v___x_40_ = 16ULL;
v___x_41_ = lean_uint64_shift_right(v_fold_39_, v___x_40_);
v___x_42_ = lean_uint64_xor(v_fold_39_, v___x_41_);
v___x_43_ = lean_uint64_to_usize(v___x_42_);
v___x_44_ = lean_usize_of_nat(v___x_30_);
v___x_45_ = ((size_t)1ULL);
v___x_46_ = lean_usize_sub(v___x_44_, v___x_45_);
v___x_47_ = lean_usize_land(v___x_43_, v___x_46_);
v___x_48_ = lean_array_uget_borrowed(v_x_20_, v___x_47_);
lean_inc(v___x_48_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 2, v___x_48_);
v___x_50_ = v___x_26_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_key_22_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v_value_23_);
lean_ctor_set(v_reuseFailAlloc_53_, 2, v___x_48_);
v___x_50_ = v_reuseFailAlloc_53_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
lean_object* v___x_51_; 
v___x_51_ = lean_array_uset(v_x_20_, v___x_47_, v___x_50_);
v_x_20_ = v___x_51_;
v_x_21_ = v_tail_24_;
goto _start;
}
}
}
else
{
return v_x_20_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(lean_object* v_i_55_, lean_object* v_source_56_, lean_object* v_target_57_){
_start:
{
lean_object* v___x_58_; uint8_t v___x_59_; 
v___x_58_ = lean_array_get_size(v_source_56_);
v___x_59_ = lean_nat_dec_lt(v_i_55_, v___x_58_);
if (v___x_59_ == 0)
{
lean_dec_ref(v_source_56_);
lean_dec(v_i_55_);
return v_target_57_;
}
else
{
lean_object* v_xs_60_; lean_object* v_es_61_; lean_object* v___x_62_; lean_object* v_source_63_; lean_object* v_target_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v_xs_60_ = lean_ensure_exclusive_array(v_source_56_);
v_es_61_ = lean_array_fget_borrowed(v_xs_60_, v_i_55_);
v___x_62_ = lean_box(0);
v_source_63_ = lean_array_fset_exclusive_no_dec(v_xs_60_, v_i_55_, v___x_62_);
v_target_64_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(v_target_57_, v_es_61_);
v___x_65_ = lean_unsigned_to_nat(1u);
v___x_66_ = lean_nat_add(v_i_55_, v___x_65_);
lean_dec(v_i_55_);
v_i_55_ = v___x_66_;
v_source_56_ = v_source_63_;
v_target_57_ = v_target_64_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(lean_object* v_data_68_){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v_nbuckets_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_69_ = lean_array_get_size(v_data_68_);
v___x_70_ = lean_unsigned_to_nat(2u);
v_nbuckets_71_ = lean_nat_mul(v___x_69_, v___x_70_);
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = lean_box(0);
v___x_74_ = lean_mk_array(v_nbuckets_71_, v___x_73_);
v___x_75_ = lean_array_propagate_mark(v_data_68_, v___x_74_);
v___x_76_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(v___x_72_, v_data_68_, v___x_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(lean_object* v_a_77_, lean_object* v_b_78_, lean_object* v_x_79_){
_start:
{
if (!lean_is_scalar(v_x_79_))
{
lean_object* v_key_80_; lean_object* v_value_81_; lean_object* v_tail_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_100_; 
v_key_80_ = lean_ctor_get(v_x_79_, 0);
v_value_81_ = lean_ctor_get(v_x_79_, 1);
v_tail_82_ = lean_ctor_get(v_x_79_, 2);
v_isSharedCheck_100_ = !lean_is_exclusive(v_x_79_);
if (v_isSharedCheck_100_ == 0)
{
v___x_84_ = v_x_79_;
v_isShared_85_ = v_isSharedCheck_100_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_tail_82_);
lean_inc(v_value_81_);
lean_inc(v_key_80_);
lean_dec(v_x_79_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_100_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v_fst_91_; lean_object* v_snd_92_; lean_object* v_fst_93_; lean_object* v_snd_94_; size_t v___x_95_; size_t v___x_96_; uint8_t v___x_97_; 
v_fst_91_ = lean_ctor_get(v_key_80_, 0);
v_snd_92_ = lean_ctor_get(v_key_80_, 1);
v_fst_93_ = lean_ctor_get(v_a_77_, 0);
v_snd_94_ = lean_ctor_get(v_a_77_, 1);
v___x_95_ = lean_ptr_addr(v_fst_91_);
v___x_96_ = lean_ptr_addr(v_fst_93_);
v___x_97_ = lean_usize_dec_eq(v___x_95_, v___x_96_);
if (v___x_97_ == 0)
{
goto v___jp_86_;
}
else
{
uint8_t v___x_98_; 
v___x_98_ = lean_nat_dec_eq(v_snd_92_, v_snd_94_);
if (v___x_98_ == 0)
{
goto v___jp_86_;
}
else
{
lean_object* v___x_99_; 
lean_del_object(v___x_84_);
lean_dec(v_value_81_);
lean_dec(v_key_80_);
v___x_99_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_99_, 0, v_a_77_);
lean_ctor_set(v___x_99_, 1, v_b_78_);
lean_ctor_set(v___x_99_, 2, v_tail_82_);
return v___x_99_;
}
}
v___jp_86_:
{
lean_object* v___x_87_; lean_object* v___x_89_; 
v___x_87_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_77_, v_b_78_, v_tail_82_);
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 2, v___x_87_);
v___x_89_ = v___x_84_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v_key_80_);
lean_ctor_set(v_reuseFailAlloc_90_, 1, v_value_81_);
lean_ctor_set(v_reuseFailAlloc_90_, 2, v___x_87_);
v___x_89_ = v_reuseFailAlloc_90_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
return v___x_89_;
}
}
}
}
else
{
lean_dec(v_b_78_);
lean_dec_ref(v_a_77_);
return v_x_79_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object* v_m_101_, lean_object* v_a_102_, lean_object* v_b_103_){
_start:
{
lean_object* v_size_104_; lean_object* v_buckets_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_155_; 
v_size_104_ = lean_ctor_get(v_m_101_, 0);
v_buckets_105_ = lean_ctor_get(v_m_101_, 1);
v_isSharedCheck_155_ = !lean_is_exclusive(v_m_101_);
if (v_isSharedCheck_155_ == 0)
{
v___x_107_ = v_m_101_;
v_isShared_108_ = v_isSharedCheck_155_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_buckets_105_);
lean_inc(v_size_104_);
lean_dec(v_m_101_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_155_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v_fst_109_; lean_object* v_snd_110_; lean_object* v___x_111_; size_t v___x_112_; size_t v___x_113_; size_t v___x_114_; uint64_t v___x_115_; uint64_t v___x_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v_fold_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; size_t v___x_124_; size_t v___x_125_; size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; lean_object* v_bkt_129_; uint8_t v___x_130_; 
v_fst_109_ = lean_ctor_get(v_a_102_, 0);
v_snd_110_ = lean_ctor_get(v_a_102_, 1);
v___x_111_ = lean_array_get_size(v_buckets_105_);
v___x_112_ = lean_ptr_addr(v_fst_109_);
v___x_113_ = ((size_t)3ULL);
v___x_114_ = lean_usize_shift_right(v___x_112_, v___x_113_);
v___x_115_ = lean_usize_to_uint64(v___x_114_);
v___x_116_ = lean_uint64_of_nat(v_snd_110_);
v___x_117_ = lean_uint64_mix_hash(v___x_115_, v___x_116_);
v___x_118_ = 32ULL;
v___x_119_ = lean_uint64_shift_right(v___x_117_, v___x_118_);
v_fold_120_ = lean_uint64_xor(v___x_117_, v___x_119_);
v___x_121_ = 16ULL;
v___x_122_ = lean_uint64_shift_right(v_fold_120_, v___x_121_);
v___x_123_ = lean_uint64_xor(v_fold_120_, v___x_122_);
v___x_124_ = lean_uint64_to_usize(v___x_123_);
v___x_125_ = lean_usize_of_nat(v___x_111_);
v___x_126_ = ((size_t)1ULL);
v___x_127_ = lean_usize_sub(v___x_125_, v___x_126_);
v___x_128_ = lean_usize_land(v___x_124_, v___x_127_);
v_bkt_129_ = lean_array_uget_borrowed(v_buckets_105_, v___x_128_);
v___x_130_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_102_, v_bkt_129_);
if (v___x_130_ == 0)
{
lean_object* v___x_131_; lean_object* v_size_x27_132_; lean_object* v___x_133_; lean_object* v_buckets_x27_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_131_ = lean_unsigned_to_nat(1u);
v_size_x27_132_ = lean_nat_add(v_size_104_, v___x_131_);
lean_dec(v_size_104_);
lean_inc(v_bkt_129_);
v___x_133_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_133_, 0, v_a_102_);
lean_ctor_set(v___x_133_, 1, v_b_103_);
lean_ctor_set(v___x_133_, 2, v_bkt_129_);
v_buckets_x27_134_ = lean_array_uset(v_buckets_105_, v___x_128_, v___x_133_);
v___x_135_ = lean_unsigned_to_nat(4u);
v___x_136_ = lean_nat_mul(v_size_x27_132_, v___x_135_);
v___x_137_ = lean_unsigned_to_nat(3u);
v___x_138_ = lean_nat_div(v___x_136_, v___x_137_);
lean_dec(v___x_136_);
v___x_139_ = lean_array_get_size(v_buckets_x27_134_);
v___x_140_ = lean_nat_dec_le(v___x_138_, v___x_139_);
lean_dec(v___x_138_);
if (v___x_140_ == 0)
{
lean_object* v_val_141_; lean_object* v___x_143_; 
v_val_141_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(v_buckets_x27_134_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v_val_141_);
lean_ctor_set(v___x_107_, 0, v_size_x27_132_);
v___x_143_ = v___x_107_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_size_x27_132_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_val_141_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
return v___x_143_;
}
}
else
{
lean_object* v___x_146_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v_buckets_x27_134_);
lean_ctor_set(v___x_107_, 0, v_size_x27_132_);
v___x_146_ = v___x_107_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_size_x27_132_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_buckets_x27_134_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
}
else
{
lean_object* v___x_148_; lean_object* v_buckets_x27_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_153_; 
lean_inc(v_bkt_129_);
v___x_148_ = lean_box(0);
v_buckets_x27_149_ = lean_array_uset(v_buckets_105_, v___x_128_, v___x_148_);
v___x_150_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_102_, v_b_103_, v_bkt_129_);
v___x_151_ = lean_array_uset(v_buckets_x27_149_, v___x_128_, v___x_150_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v___x_151_);
v___x_153_ = v___x_107_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_size_104_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(lean_object* v_key_156_, lean_object* v_r_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
lean_inc_ref(v_r_157_);
v___x_160_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_158_, v_key_156_, v_r_157_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_r_157_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
v___x_162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
lean_ctor_set(v___x_162_, 1, v_a_159_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object* v_key_163_, lean_object* v_r_164_, lean_object* v_a_165_, uint8_t v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_163_, v_r_164_, v_a_165_, v_a_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___boxed(lean_object* v_key_170_, lean_object* v_r_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
uint8_t v_a_boxed_176_; lean_object* v_res_177_; 
v_a_boxed_176_ = lean_unbox(v_a_173_);
v_res_177_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_170_, v_r_171_, v_a_172_, v_a_boxed_176_, v_a_174_, v_a_175_);
lean_dec_ref(v_a_174_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0(lean_object* v_00_u03b2_178_, lean_object* v_m_179_, lean_object* v_a_180_, lean_object* v_b_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0___redArg(v_m_179_, v_a_180_, v_b_181_);
return v___x_182_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object* v_00_u03b2_183_, lean_object* v_a_184_, lean_object* v_x_185_){
_start:
{
uint8_t v___x_186_; 
v___x_186_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_a_184_, v_x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object* v_00_u03b2_187_, lean_object* v_a_188_, lean_object* v_x_189_){
_start:
{
uint8_t v_res_190_; lean_object* v_r_191_; 
v_res_190_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__0(v_00_u03b2_187_, v_a_188_, v_x_189_);
lean_dec(v_x_189_);
lean_dec_ref(v_a_188_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1(lean_object* v_00_u03b2_192_, lean_object* v_data_193_){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1___redArg(v_data_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2(lean_object* v_00_u03b2_195_, lean_object* v_a_196_, lean_object* v_b_197_, lean_object* v_x_198_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__2___redArg(v_a_196_, v_b_197_, v_x_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_200_, lean_object* v_i_201_, lean_object* v_source_202_, lean_object* v_target_203_){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2___redArg(v_i_201_, v_source_202_, v_target_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_205_, lean_object* v_x_206_, lean_object* v_x_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save_spec__0_spec__1_spec__2_spec__3___redArg(v_x_206_, v_x_207_);
return v___x_208_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4(void){
_start:
{
lean_object* v___x_215_; lean_object* v___f_216_; 
v___x_215_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_216_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_216_, 0, v___x_215_);
return v___f_216_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5(void){
_start:
{
lean_object* v___f_217_; lean_object* v___f_218_; lean_object* v___f_219_; 
v___f_217_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__4);
v___f_218_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__0));
v___f_219_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_219_, 0, v___f_218_);
lean_closure_set(v___f_219_, 1, v___f_217_);
return v___f_219_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__9));
v___x_240_ = l_ReaderT_instMonad___redArg(v___x_239_);
return v___x_240_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__10);
v___x_242_ = l_ReaderT_instMonad___redArg(v___x_241_);
return v___x_242_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___x_244_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_244_, 0, lean_box(0));
lean_closure_set(v___x_244_, 1, lean_box(0));
lean_closure_set(v___x_244_, 2, v___x_243_);
return v___x_244_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15(void){
_start:
{
lean_object* v___x_245_; lean_object* v___f_246_; 
v___x_245_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___f_246_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_246_, 0, v___x_245_);
return v___f_246_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14(void){
_start:
{
lean_object* v___x_247_; lean_object* v___f_248_; 
v___x_247_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___f_248_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_248_, 0, v___x_247_);
return v___f_248_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13(void){
_start:
{
lean_object* v___x_249_; lean_object* v___f_250_; 
v___x_249_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___f_250_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_250_, 0, v___x_249_);
return v___f_250_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___x_252_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_252_, 0, lean_box(0));
lean_closure_set(v___x_252_, 1, lean_box(0));
lean_closure_set(v___x_252_, 2, v___x_251_);
return v___x_252_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12(void){
_start:
{
lean_object* v___x_253_; lean_object* v___f_254_; 
v___x_253_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___f_254_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_254_, 0, v___x_253_);
return v___f_254_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16(void){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___x_256_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_256_, 0, lean_box(0));
lean_closure_set(v___x_256_, 1, lean_box(0));
lean_closure_set(v___x_256_, 2, v___x_255_);
return v___x_256_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17(void){
_start:
{
lean_object* v___f_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___f_257_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__12);
v___x_258_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__16);
v___x_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
lean_ctor_set(v___x_259_, 1, v___f_257_);
return v___x_259_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19(void){
_start:
{
lean_object* v___f_260_; lean_object* v___f_261_; lean_object* v___f_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___f_260_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__15);
v___f_261_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__14);
v___f_262_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__13);
v___x_263_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__18);
v___x_264_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__17);
v___x_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set(v___x_265_, 1, v___x_263_);
lean_ctor_set(v___x_265_, 2, v___f_262_);
lean_ctor_set(v___x_265_, 3, v___f_261_);
lean_ctor_set(v___x_265_, 4, v___f_260_);
return v___x_265_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__20);
v___x_267_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__19);
v___x_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
lean_ctor_set(v___x_268_, 1, v___x_266_);
return v___x_268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22(void){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_269_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___x_270_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 3);
lean_closure_set(v___x_270_, 0, lean_box(0));
lean_closure_set(v___x_270_, 1, lean_box(0));
lean_closure_set(v___x_270_, 2, v___x_269_);
return v___x_270_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = l_Lean_instInhabitedExpr;
v___x_272_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21);
v___x_273_ = l_instInhabitedOfMonad___redArg(v___x_272_, v___x_271_);
return v___x_273_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_277_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__26));
v___x_278_ = lean_unsigned_to_nat(67u);
v___x_279_ = lean_unsigned_to_nat(35u);
v___x_280_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__25));
v___x_281_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__24));
v___x_282_ = l_mkPanicMessageWithDecl(v___x_281_, v___x_280_, v___x_279_, v___x_278_, v___x_277_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(lean_object* v_e_283_, lean_object* v_offset_284_, lean_object* v_fn_285_, lean_object* v_a_286_, uint8_t v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v_share1_293_; lean_object* v_assertShared_294_; lean_object* v_isDebugEnabled_295_; lean_object* v___x_296_; lean_object* v___f_297_; lean_object* v___f_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_290_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__11);
v___x_291_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__21);
v___x_292_ = l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM;
v_share1_293_ = lean_ctor_get(v___x_292_, 0);
v_assertShared_294_ = lean_ctor_get(v___x_292_, 1);
v_isDebugEnabled_295_ = lean_ctor_get(v___x_292_, 2);
v___x_296_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__22);
lean_inc(v_share1_293_);
v___f_297_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_297_, 0, v_share1_293_);
lean_closure_set(v___f_297_, 1, v___x_296_);
lean_inc(v_assertShared_294_);
v___f_298_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1), 3, 2);
lean_closure_set(v___f_298_, 0, v_assertShared_294_);
lean_closure_set(v___f_298_, 1, v___x_296_);
lean_inc(v_isDebugEnabled_295_);
v___x_299_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 5);
lean_closure_set(v___x_299_, 0, lean_box(0));
lean_closure_set(v___x_299_, 1, lean_box(0));
lean_closure_set(v___x_299_, 2, v___x_290_);
lean_closure_set(v___x_299_, 3, lean_box(0));
lean_closure_set(v___x_299_, 4, v_isDebugEnabled_295_);
v___x_300_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_300_, 0, v___f_297_);
lean_ctor_set(v___x_300_, 1, v___f_298_);
lean_ctor_set(v___x_300_, 2, v___x_299_);
switch(lean_ptr_tag(v_e_283_))
{
case 5:
{
lean_object* v_fn_301_; lean_object* v_arg_302_; lean_object* v___x_303_; 
v_fn_301_ = lean_ctor_get(v_e_283_, 0);
v_arg_302_ = lean_ctor_get(v_e_283_, 1);
lean_inc_ref(v_fn_285_);
lean_inc(v_offset_284_);
lean_inc_ref(v_fn_301_);
v___x_303_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_fn_301_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; lean_object* v_a_305_; lean_object* v_fst_306_; lean_object* v_snd_307_; lean_object* v___x_308_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
lean_inc(v_a_304_);
v_a_305_ = lean_ctor_get(v___x_303_, 1);
lean_inc(v_a_305_);
lean_dec_ref_known(v___x_303_, 2);
v_fst_306_ = lean_ctor_get(v_a_304_, 0);
lean_inc(v_fst_306_);
v_snd_307_ = lean_ctor_get(v_a_304_, 1);
lean_inc(v_snd_307_);
lean_dec(v_a_304_);
lean_inc_ref(v_arg_302_);
v___x_308_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_arg_302_, v_offset_284_, v_fn_285_, v_snd_307_, v_a_287_, v_a_288_, v_a_305_);
if (lean_ptr_tag(v___x_308_) == 0)
{
lean_object* v_a_309_; lean_object* v_a_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_338_; 
v_a_309_ = lean_ctor_get(v___x_308_, 0);
v_a_310_ = lean_ctor_get(v___x_308_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_338_ == 0)
{
v___x_312_ = v___x_308_;
v_isShared_313_ = v_isSharedCheck_338_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_a_310_);
lean_inc(v_a_309_);
lean_dec(v___x_308_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_338_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v_fst_314_; lean_object* v_snd_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_337_; 
v_fst_314_ = lean_ctor_get(v_a_309_, 0);
v_snd_315_ = lean_ctor_get(v_a_309_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_a_309_);
if (v_isSharedCheck_337_ == 0)
{
v___x_317_ = v_a_309_;
v_isShared_318_ = v_isSharedCheck_337_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_snd_315_);
lean_inc(v_fst_314_);
lean_dec(v_a_309_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_337_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
size_t v___x_319_; size_t v___x_320_; uint8_t v___x_321_; 
v___x_319_ = lean_ptr_addr(v_fn_301_);
v___x_320_ = lean_ptr_addr(v_fst_306_);
v___x_321_ = lean_usize_dec_eq(v___x_319_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_9536__overap_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
lean_del_object(v___x_317_);
lean_del_object(v___x_312_);
lean_dec_ref_known(v_e_283_, 2);
v___x_9536__overap_322_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v___x_300_, v___x_291_, v_fst_306_, v_fst_314_);
v___x_323_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_324_ = lean_apply_4(v___x_9536__overap_322_, v_snd_315_, v___x_323_, v_a_288_, v_a_310_);
return v___x_324_;
}
else
{
size_t v___x_325_; size_t v___x_326_; uint8_t v___x_327_; 
v___x_325_ = lean_ptr_addr(v_arg_302_);
v___x_326_ = lean_ptr_addr(v_fst_314_);
v___x_327_ = lean_usize_dec_eq(v___x_325_, v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_9539__overap_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
lean_del_object(v___x_317_);
lean_del_object(v___x_312_);
lean_dec_ref_known(v_e_283_, 2);
v___x_9539__overap_328_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v___x_300_, v___x_291_, v_fst_306_, v_fst_314_);
v___x_329_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_330_ = lean_apply_4(v___x_9539__overap_328_, v_snd_315_, v___x_329_, v_a_288_, v_a_310_);
return v___x_330_;
}
else
{
lean_object* v___x_332_; 
lean_dec(v_fst_314_);
lean_dec(v_fst_306_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v_e_283_);
v___x_332_ = v___x_317_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_snd_315_);
v___x_332_ = v_reuseFailAlloc_336_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
lean_object* v___x_334_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 0, v___x_332_);
v___x_334_ = v___x_312_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_a_310_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_306_);
lean_dec_ref_known(v_e_283_, 2);
lean_dec_ref_known(v___x_300_, 3);
return v___x_308_;
}
}
else
{
lean_dec_ref_known(v_e_283_, 2);
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
return v___x_303_;
}
}
case 6:
{
lean_object* v_binderName_339_; lean_object* v_binderType_340_; lean_object* v_body_341_; uint8_t v_binderInfo_342_; lean_object* v___x_343_; 
v_binderName_339_ = lean_ctor_get(v_e_283_, 0);
v_binderType_340_ = lean_ctor_get(v_e_283_, 1);
v_body_341_ = lean_ctor_get(v_e_283_, 2);
v_binderInfo_342_ = lean_ctor_get_uint8(v_e_283_, sizeof(void*)*3 + 8);
lean_inc_ref(v_fn_285_);
lean_inc(v_offset_284_);
lean_inc_ref(v_binderType_340_);
v___x_343_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_binderType_340_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; lean_object* v_a_345_; lean_object* v_fst_346_; lean_object* v_snd_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_a_344_);
v_a_345_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_a_345_);
lean_dec_ref_known(v___x_343_, 2);
v_fst_346_ = lean_ctor_get(v_a_344_, 0);
lean_inc(v_fst_346_);
v_snd_347_ = lean_ctor_get(v_a_344_, 1);
lean_inc(v_snd_347_);
lean_dec(v_a_344_);
v___x_348_ = lean_unsigned_to_nat(1u);
v___x_349_ = lean_nat_add(v_offset_284_, v___x_348_);
lean_dec(v_offset_284_);
lean_inc_ref(v_body_341_);
v___x_350_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_body_341_, v___x_349_, v_fn_285_, v_snd_347_, v_a_287_, v_a_288_, v_a_345_);
if (lean_ptr_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v_a_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_380_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
v_a_352_ = lean_ctor_get(v___x_350_, 1);
v_isSharedCheck_380_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_380_ == 0)
{
v___x_354_ = v___x_350_;
v_isShared_355_ = v_isSharedCheck_380_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_a_352_);
lean_inc(v_a_351_);
lean_dec(v___x_350_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_380_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v_fst_356_; lean_object* v_snd_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_379_; 
v_fst_356_ = lean_ctor_get(v_a_351_, 0);
v_snd_357_ = lean_ctor_get(v_a_351_, 1);
v_isSharedCheck_379_ = !lean_is_exclusive(v_a_351_);
if (v_isSharedCheck_379_ == 0)
{
v___x_359_ = v_a_351_;
v_isShared_360_ = v_isSharedCheck_379_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_snd_357_);
lean_inc(v_fst_356_);
lean_dec(v_a_351_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_379_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
size_t v___x_361_; size_t v___x_362_; uint8_t v___x_363_; 
v___x_361_ = lean_ptr_addr(v_binderType_340_);
v___x_362_ = lean_ptr_addr(v_fst_346_);
v___x_363_ = lean_usize_dec_eq(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_9542__overap_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
lean_inc(v_binderName_339_);
lean_del_object(v___x_359_);
lean_del_object(v___x_354_);
lean_dec_ref_known(v_e_283_, 3);
v___x_9542__overap_364_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v___x_300_, v___x_291_, v_binderName_339_, v_binderInfo_342_, v_fst_346_, v_fst_356_);
v___x_365_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_366_ = lean_apply_4(v___x_9542__overap_364_, v_snd_357_, v___x_365_, v_a_288_, v_a_352_);
return v___x_366_;
}
else
{
size_t v___x_367_; size_t v___x_368_; uint8_t v___x_369_; 
v___x_367_ = lean_ptr_addr(v_body_341_);
v___x_368_ = lean_ptr_addr(v_fst_356_);
v___x_369_ = lean_usize_dec_eq(v___x_367_, v___x_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_9545__overap_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
lean_inc(v_binderName_339_);
lean_del_object(v___x_359_);
lean_del_object(v___x_354_);
lean_dec_ref_known(v_e_283_, 3);
v___x_9545__overap_370_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v___x_300_, v___x_291_, v_binderName_339_, v_binderInfo_342_, v_fst_346_, v_fst_356_);
v___x_371_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_372_ = lean_apply_4(v___x_9545__overap_370_, v_snd_357_, v___x_371_, v_a_288_, v_a_352_);
return v___x_372_;
}
else
{
lean_object* v___x_374_; 
lean_dec(v_fst_356_);
lean_dec(v_fst_346_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v_e_283_);
v___x_374_ = v___x_359_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_snd_357_);
v___x_374_ = v_reuseFailAlloc_378_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_376_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 0, v___x_374_);
v___x_376_ = v___x_354_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_a_352_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_346_);
lean_dec_ref_known(v_e_283_, 3);
lean_dec_ref_known(v___x_300_, 3);
return v___x_350_;
}
}
else
{
lean_dec_ref_known(v_e_283_, 3);
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
return v___x_343_;
}
}
case 7:
{
lean_object* v_binderName_381_; lean_object* v_binderType_382_; lean_object* v_body_383_; uint8_t v_binderInfo_384_; lean_object* v___x_385_; 
v_binderName_381_ = lean_ctor_get(v_e_283_, 0);
v_binderType_382_ = lean_ctor_get(v_e_283_, 1);
v_body_383_ = lean_ctor_get(v_e_283_, 2);
v_binderInfo_384_ = lean_ctor_get_uint8(v_e_283_, sizeof(void*)*3 + 8);
lean_inc_ref(v_fn_285_);
lean_inc(v_offset_284_);
lean_inc_ref(v_binderType_382_);
v___x_385_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_binderType_382_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v_a_387_; lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
lean_inc(v_a_386_);
v_a_387_ = lean_ctor_get(v___x_385_, 1);
lean_inc(v_a_387_);
lean_dec_ref_known(v___x_385_, 2);
v_fst_388_ = lean_ctor_get(v_a_386_, 0);
lean_inc(v_fst_388_);
v_snd_389_ = lean_ctor_get(v_a_386_, 1);
lean_inc(v_snd_389_);
lean_dec(v_a_386_);
v___x_390_ = lean_unsigned_to_nat(1u);
v___x_391_ = lean_nat_add(v_offset_284_, v___x_390_);
lean_dec(v_offset_284_);
lean_inc_ref(v_body_383_);
v___x_392_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_body_383_, v___x_391_, v_fn_285_, v_snd_389_, v_a_287_, v_a_288_, v_a_387_);
if (lean_ptr_tag(v___x_392_) == 0)
{
lean_object* v_a_393_; lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_422_; 
v_a_393_ = lean_ctor_get(v___x_392_, 0);
v_a_394_ = lean_ctor_get(v___x_392_, 1);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_422_ == 0)
{
v___x_396_ = v___x_392_;
v_isShared_397_ = v_isSharedCheck_422_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_inc(v_a_393_);
lean_dec(v___x_392_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_422_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v_fst_398_; lean_object* v_snd_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_421_; 
v_fst_398_ = lean_ctor_get(v_a_393_, 0);
v_snd_399_ = lean_ctor_get(v_a_393_, 1);
v_isSharedCheck_421_ = !lean_is_exclusive(v_a_393_);
if (v_isSharedCheck_421_ == 0)
{
v___x_401_ = v_a_393_;
v_isShared_402_ = v_isSharedCheck_421_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_snd_399_);
lean_inc(v_fst_398_);
lean_dec(v_a_393_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_421_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
size_t v___x_403_; size_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = lean_ptr_addr(v_binderType_382_);
v___x_404_ = lean_ptr_addr(v_fst_388_);
v___x_405_ = lean_usize_dec_eq(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_9548__overap_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
lean_inc(v_binderName_381_);
lean_del_object(v___x_401_);
lean_del_object(v___x_396_);
lean_dec_ref_known(v_e_283_, 3);
v___x_9548__overap_406_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v___x_300_, v___x_291_, v_binderName_381_, v_binderInfo_384_, v_fst_388_, v_fst_398_);
v___x_407_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_408_ = lean_apply_4(v___x_9548__overap_406_, v_snd_399_, v___x_407_, v_a_288_, v_a_394_);
return v___x_408_;
}
else
{
size_t v___x_409_; size_t v___x_410_; uint8_t v___x_411_; 
v___x_409_ = lean_ptr_addr(v_body_383_);
v___x_410_ = lean_ptr_addr(v_fst_398_);
v___x_411_ = lean_usize_dec_eq(v___x_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_9551__overap_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
lean_inc(v_binderName_381_);
lean_del_object(v___x_401_);
lean_del_object(v___x_396_);
lean_dec_ref_known(v_e_283_, 3);
v___x_9551__overap_412_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v___x_300_, v___x_291_, v_binderName_381_, v_binderInfo_384_, v_fst_388_, v_fst_398_);
v___x_413_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_414_ = lean_apply_4(v___x_9551__overap_412_, v_snd_399_, v___x_413_, v_a_288_, v_a_394_);
return v___x_414_;
}
else
{
lean_object* v___x_416_; 
lean_dec(v_fst_398_);
lean_dec(v_fst_388_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_402_ == 0)
{
lean_ctor_set(v___x_401_, 0, v_e_283_);
v___x_416_ = v___x_401_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_snd_399_);
v___x_416_ = v_reuseFailAlloc_420_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
lean_object* v___x_418_; 
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v___x_416_);
v___x_418_ = v___x_396_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_a_394_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_388_);
lean_dec_ref_known(v_e_283_, 3);
lean_dec_ref_known(v___x_300_, 3);
return v___x_392_;
}
}
else
{
lean_dec_ref_known(v_e_283_, 3);
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
return v___x_385_;
}
}
case 8:
{
lean_object* v_declName_423_; lean_object* v_type_424_; lean_object* v_value_425_; lean_object* v_body_426_; uint8_t v_nondep_427_; lean_object* v___x_428_; 
v_declName_423_ = lean_ctor_get(v_e_283_, 0);
v_type_424_ = lean_ctor_get(v_e_283_, 1);
v_value_425_ = lean_ctor_get(v_e_283_, 2);
v_body_426_ = lean_ctor_get(v_e_283_, 3);
v_nondep_427_ = lean_ctor_get_uint8(v_e_283_, sizeof(void*)*4 + 8);
lean_inc_ref(v_fn_285_);
lean_inc(v_offset_284_);
lean_inc_ref(v_type_424_);
v___x_428_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_type_424_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v_a_430_; lean_object* v_fst_431_; lean_object* v_snd_432_; lean_object* v___x_433_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_429_);
v_a_430_ = lean_ctor_get(v___x_428_, 1);
lean_inc(v_a_430_);
lean_dec_ref_known(v___x_428_, 2);
v_fst_431_ = lean_ctor_get(v_a_429_, 0);
lean_inc(v_fst_431_);
v_snd_432_ = lean_ctor_get(v_a_429_, 1);
lean_inc(v_snd_432_);
lean_dec(v_a_429_);
lean_inc_ref(v_fn_285_);
lean_inc(v_offset_284_);
lean_inc_ref(v_value_425_);
v___x_433_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_value_425_, v_offset_284_, v_fn_285_, v_snd_432_, v_a_287_, v_a_288_, v_a_430_);
if (lean_ptr_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; lean_object* v_a_435_; lean_object* v_fst_436_; lean_object* v_snd_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
v_a_435_ = lean_ctor_get(v___x_433_, 1);
lean_inc(v_a_435_);
lean_dec_ref_known(v___x_433_, 2);
v_fst_436_ = lean_ctor_get(v_a_434_, 0);
lean_inc(v_fst_436_);
v_snd_437_ = lean_ctor_get(v_a_434_, 1);
lean_inc(v_snd_437_);
lean_dec(v_a_434_);
v___x_438_ = lean_unsigned_to_nat(1u);
v___x_439_ = lean_nat_add(v_offset_284_, v___x_438_);
lean_dec(v_offset_284_);
lean_inc_ref(v_body_426_);
v___x_440_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_body_426_, v___x_439_, v_fn_285_, v_snd_437_, v_a_287_, v_a_288_, v_a_435_);
if (lean_ptr_tag(v___x_440_) == 0)
{
lean_object* v_a_441_; lean_object* v_a_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_476_; 
v_a_441_ = lean_ctor_get(v___x_440_, 0);
v_a_442_ = lean_ctor_get(v___x_440_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_440_);
if (v_isSharedCheck_476_ == 0)
{
v___x_444_ = v___x_440_;
v_isShared_445_ = v_isSharedCheck_476_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_a_442_);
lean_inc(v_a_441_);
lean_dec(v___x_440_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_476_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v_fst_446_; lean_object* v_snd_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_475_; 
v_fst_446_ = lean_ctor_get(v_a_441_, 0);
v_snd_447_ = lean_ctor_get(v_a_441_, 1);
v_isSharedCheck_475_ = !lean_is_exclusive(v_a_441_);
if (v_isSharedCheck_475_ == 0)
{
v___x_449_ = v_a_441_;
v_isShared_450_ = v_isSharedCheck_475_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_snd_447_);
lean_inc(v_fst_446_);
lean_dec(v_a_441_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_475_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
size_t v___x_451_; size_t v___x_452_; uint8_t v___x_453_; 
v___x_451_ = lean_ptr_addr(v_type_424_);
v___x_452_ = lean_ptr_addr(v_fst_431_);
v___x_453_ = lean_usize_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_9554__overap_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
lean_inc(v_declName_423_);
lean_del_object(v___x_449_);
lean_del_object(v___x_444_);
lean_dec_ref_known(v_e_283_, 4);
v___x_9554__overap_454_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v___x_300_, v___x_291_, v_declName_423_, v_fst_431_, v_fst_436_, v_fst_446_, v_nondep_427_);
v___x_455_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_456_ = lean_apply_4(v___x_9554__overap_454_, v_snd_447_, v___x_455_, v_a_288_, v_a_442_);
return v___x_456_;
}
else
{
size_t v___x_457_; size_t v___x_458_; uint8_t v___x_459_; 
v___x_457_ = lean_ptr_addr(v_value_425_);
v___x_458_ = lean_ptr_addr(v_fst_436_);
v___x_459_ = lean_usize_dec_eq(v___x_457_, v___x_458_);
if (v___x_459_ == 0)
{
lean_object* v___x_9557__overap_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
lean_inc(v_declName_423_);
lean_del_object(v___x_449_);
lean_del_object(v___x_444_);
lean_dec_ref_known(v_e_283_, 4);
v___x_9557__overap_460_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v___x_300_, v___x_291_, v_declName_423_, v_fst_431_, v_fst_436_, v_fst_446_, v_nondep_427_);
v___x_461_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_462_ = lean_apply_4(v___x_9557__overap_460_, v_snd_447_, v___x_461_, v_a_288_, v_a_442_);
return v___x_462_;
}
else
{
size_t v___x_463_; size_t v___x_464_; uint8_t v___x_465_; 
v___x_463_ = lean_ptr_addr(v_body_426_);
v___x_464_ = lean_ptr_addr(v_fst_446_);
v___x_465_ = lean_usize_dec_eq(v___x_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_9560__overap_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
lean_inc(v_declName_423_);
lean_del_object(v___x_449_);
lean_del_object(v___x_444_);
lean_dec_ref_known(v_e_283_, 4);
v___x_9560__overap_466_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v___x_300_, v___x_291_, v_declName_423_, v_fst_431_, v_fst_436_, v_fst_446_, v_nondep_427_);
v___x_467_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_468_ = lean_apply_4(v___x_9560__overap_466_, v_snd_447_, v___x_467_, v_a_288_, v_a_442_);
return v___x_468_;
}
else
{
lean_object* v___x_470_; 
lean_dec(v_fst_446_);
lean_dec(v_fst_436_);
lean_dec(v_fst_431_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v_e_283_);
v___x_470_ = v___x_449_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_snd_447_);
v___x_470_ = v_reuseFailAlloc_474_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
lean_object* v___x_472_; 
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___x_470_);
v___x_472_ = v___x_444_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_470_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v_a_442_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_436_);
lean_dec(v_fst_431_);
lean_dec_ref_known(v_e_283_, 4);
lean_dec_ref_known(v___x_300_, 3);
return v___x_440_;
}
}
else
{
lean_dec(v_fst_431_);
lean_dec_ref_known(v_e_283_, 4);
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
return v___x_433_;
}
}
else
{
lean_dec_ref_known(v_e_283_, 4);
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
return v___x_428_;
}
}
case 10:
{
lean_object* v_data_477_; lean_object* v_expr_478_; lean_object* v___x_479_; 
v_data_477_ = lean_ctor_get(v_e_283_, 0);
v_expr_478_ = lean_ctor_get(v_e_283_, 1);
lean_inc_ref(v_expr_478_);
v___x_479_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_expr_478_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_479_) == 0)
{
lean_object* v_a_480_; lean_object* v_a_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_503_; 
v_a_480_ = lean_ctor_get(v___x_479_, 0);
v_a_481_ = lean_ctor_get(v___x_479_, 1);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_503_ == 0)
{
v___x_483_ = v___x_479_;
v_isShared_484_ = v_isSharedCheck_503_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_a_481_);
lean_inc(v_a_480_);
lean_dec(v___x_479_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_503_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v_fst_485_; lean_object* v_snd_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_502_; 
v_fst_485_ = lean_ctor_get(v_a_480_, 0);
v_snd_486_ = lean_ctor_get(v_a_480_, 1);
v_isSharedCheck_502_ = !lean_is_exclusive(v_a_480_);
if (v_isSharedCheck_502_ == 0)
{
v___x_488_ = v_a_480_;
v_isShared_489_ = v_isSharedCheck_502_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_snd_486_);
lean_inc(v_fst_485_);
lean_dec(v_a_480_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_502_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
size_t v___x_490_; size_t v___x_491_; uint8_t v___x_492_; 
v___x_490_ = lean_ptr_addr(v_expr_478_);
v___x_491_ = lean_ptr_addr(v_fst_485_);
v___x_492_ = lean_usize_dec_eq(v___x_490_, v___x_491_);
if (v___x_492_ == 0)
{
lean_object* v___x_9563__overap_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
lean_inc(v_data_477_);
lean_del_object(v___x_488_);
lean_del_object(v___x_483_);
lean_dec_ref_known(v_e_283_, 2);
v___x_9563__overap_493_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v___x_300_, v___x_291_, v_data_477_, v_fst_485_);
v___x_494_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_495_ = lean_apply_4(v___x_9563__overap_493_, v_snd_486_, v___x_494_, v_a_288_, v_a_481_);
return v___x_495_;
}
else
{
lean_object* v___x_497_; 
lean_dec(v_fst_485_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 0, v_e_283_);
v___x_497_ = v___x_488_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_snd_486_);
v___x_497_ = v_reuseFailAlloc_501_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_499_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v___x_497_);
v___x_499_ = v___x_483_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_a_481_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_283_, 2);
lean_dec_ref_known(v___x_300_, 3);
return v___x_479_;
}
}
case 11:
{
lean_object* v_typeName_504_; lean_object* v_idx_505_; lean_object* v_struct_506_; lean_object* v___x_507_; 
v_typeName_504_ = lean_ctor_get(v_e_283_, 0);
v_idx_505_ = lean_ctor_get(v_e_283_, 1);
v_struct_506_ = lean_ctor_get(v_e_283_, 2);
lean_inc_ref(v_struct_506_);
v___x_507_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_struct_506_, v_offset_284_, v_fn_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v_a_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_531_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
v_a_509_ = lean_ctor_get(v___x_507_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_531_ == 0)
{
v___x_511_ = v___x_507_;
v_isShared_512_ = v_isSharedCheck_531_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_a_509_);
lean_inc(v_a_508_);
lean_dec(v___x_507_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_531_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v_fst_513_; lean_object* v_snd_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_530_; 
v_fst_513_ = lean_ctor_get(v_a_508_, 0);
v_snd_514_ = lean_ctor_get(v_a_508_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_a_508_);
if (v_isSharedCheck_530_ == 0)
{
v___x_516_ = v_a_508_;
v_isShared_517_ = v_isSharedCheck_530_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_snd_514_);
lean_inc(v_fst_513_);
lean_dec(v_a_508_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_530_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
size_t v___x_518_; size_t v___x_519_; uint8_t v___x_520_; 
v___x_518_ = lean_ptr_addr(v_struct_506_);
v___x_519_ = lean_ptr_addr(v_fst_513_);
v___x_520_ = lean_usize_dec_eq(v___x_518_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_9566__overap_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
lean_inc(v_idx_505_);
lean_inc(v_typeName_504_);
lean_del_object(v___x_516_);
lean_del_object(v___x_511_);
lean_dec_ref_known(v_e_283_, 3);
v___x_9566__overap_521_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v___x_300_, v___x_291_, v_typeName_504_, v_idx_505_, v_fst_513_);
v___x_522_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_523_ = lean_apply_4(v___x_9566__overap_521_, v_snd_514_, v___x_522_, v_a_288_, v_a_509_);
return v___x_523_;
}
else
{
lean_object* v___x_525_; 
lean_dec(v_fst_513_);
lean_dec_ref_known(v___x_300_, 3);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v_e_283_);
v___x_525_ = v___x_516_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_e_283_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_snd_514_);
v___x_525_ = v_reuseFailAlloc_529_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_527_; 
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 0, v___x_525_);
v___x_527_ = v___x_511_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_a_509_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_283_, 3);
lean_dec_ref_known(v___x_300_, 3);
return v___x_507_;
}
}
default: 
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_9568__overap_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
lean_dec_ref_known(v___x_300_, 3);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_284_);
lean_dec_ref(v_e_283_);
v___x_532_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__23);
v___x_533_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__27);
v___x_9568__overap_534_ = l_panic___redArg(v___x_532_, v___x_533_);
v___x_535_ = lean_box(v_a_287_);
lean_inc_ref(v_a_288_);
v___x_536_ = lean_apply_4(v___x_9568__overap_534_, v_a_286_, v___x_535_, v_a_288_, v_a_289_);
return v___x_536_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(lean_object* v_e_537_, lean_object* v_offset_538_, lean_object* v_f_539_, lean_object* v_a_540_, uint8_t v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
lean_object* v___f_544_; lean_object* v_key_545_; lean_object* v___f_546_; lean_object* v___x_547_; 
v___f_544_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__3));
lean_inc(v_offset_538_);
lean_inc_ref(v_e_537_);
v_key_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_545_, 0, v_e_537_);
lean_ctor_set(v_key_545_, 1, v_offset_538_);
v___f_546_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___closed__5);
lean_inc_ref(v_key_545_);
v___x_547_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_546_, v___f_544_, v_a_540_, v_key_545_);
if (lean_obj_tag(v___x_547_) == 1)
{
lean_object* v_val_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
lean_dec_ref_known(v_key_545_, 2);
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
lean_dec_ref(v_e_537_);
v_val_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_val_548_);
lean_dec_ref_known(v___x_547_, 1);
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v_val_548_);
lean_ctor_set(v___x_549_, 1, v_a_540_);
v___x_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
lean_ctor_set(v___x_550_, 1, v_a_543_);
return v___x_550_;
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; 
lean_dec(v___x_547_);
v___x_551_ = lean_box(v_a_541_);
lean_inc_ref(v_f_539_);
lean_inc_ref(v_a_542_);
lean_inc(v_offset_538_);
lean_inc_ref(v_e_537_);
v___x_552_ = lean_apply_5(v_f_539_, v_e_537_, v_offset_538_, v___x_551_, v_a_542_, v_a_543_);
if (lean_ptr_tag(v___x_552_) == 0)
{
lean_object* v_a_553_; 
v_a_553_ = lean_ctor_get(v___x_552_, 0);
lean_inc(v_a_553_);
if (lean_obj_tag(v_a_553_) == 1)
{
lean_object* v_a_554_; lean_object* v_val_555_; lean_object* v___x_556_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
lean_dec_ref(v_e_537_);
v_a_554_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_554_);
lean_dec_ref_known(v___x_552_, 2);
v_val_555_ = lean_ctor_get(v_a_553_, 0);
lean_inc(v_val_555_);
lean_dec_ref_known(v_a_553_, 1);
v___x_556_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_val_555_, v_a_540_, v_a_554_);
return v___x_556_;
}
else
{
lean_dec(v_a_553_);
switch(lean_ptr_tag(v_e_537_))
{
case 9:
{
lean_object* v_a_557_; lean_object* v___x_558_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_557_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_557_);
lean_dec_ref_known(v___x_552_, 2);
v___x_558_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_557_);
return v___x_558_;
}
case 2:
{
lean_object* v_a_559_; lean_object* v___x_560_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_559_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_559_);
lean_dec_ref_known(v___x_552_, 2);
v___x_560_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_559_);
return v___x_560_;
}
case 0:
{
lean_object* v_a_561_; lean_object* v___x_562_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_561_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_561_);
lean_dec_ref_known(v___x_552_, 2);
v___x_562_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_561_);
return v___x_562_;
}
case 1:
{
lean_object* v_a_563_; lean_object* v___x_564_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_563_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_563_);
lean_dec_ref_known(v___x_552_, 2);
v___x_564_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_563_);
return v___x_564_;
}
case 4:
{
lean_object* v_a_565_; lean_object* v___x_566_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_565_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_565_);
lean_dec_ref_known(v___x_552_, 2);
v___x_566_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_565_);
return v___x_566_;
}
case 3:
{
lean_object* v_a_567_; lean_object* v___x_568_; 
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
v_a_567_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_567_);
lean_dec_ref_known(v___x_552_, 2);
v___x_568_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_e_537_, v_a_540_, v_a_567_);
return v___x_568_;
}
default: 
{
lean_object* v_a_569_; lean_object* v___x_570_; 
v_a_569_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_a_569_);
lean_dec_ref_known(v___x_552_, 2);
v___x_570_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(v_e_537_, v_offset_538_, v_f_539_, v_a_540_, v_a_541_, v_a_542_, v_a_569_);
if (lean_ptr_tag(v___x_570_) == 0)
{
lean_object* v_a_571_; lean_object* v_a_572_; lean_object* v_fst_573_; lean_object* v_snd_574_; lean_object* v___x_575_; 
v_a_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_a_571_);
v_a_572_ = lean_ctor_get(v___x_570_, 1);
lean_inc(v_a_572_);
lean_dec_ref_known(v___x_570_, 2);
v_fst_573_ = lean_ctor_get(v_a_571_, 0);
lean_inc(v_fst_573_);
v_snd_574_ = lean_ctor_get(v_a_571_, 1);
lean_inc(v_snd_574_);
lean_dec(v_a_571_);
v___x_575_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save___redArg(v_key_545_, v_fst_573_, v_snd_574_, v_a_572_);
return v___x_575_;
}
else
{
lean_dec_ref_known(v_key_545_, 2);
return v___x_570_;
}
}
}
}
}
else
{
lean_object* v_a_576_; lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_584_; 
lean_dec_ref_known(v_key_545_, 2);
lean_dec_ref(v_a_540_);
lean_dec_ref(v_f_539_);
lean_dec(v_offset_538_);
lean_dec_ref(v_e_537_);
v_a_576_ = lean_ctor_get(v___x_552_, 0);
v_a_577_ = lean_ctor_get(v___x_552_, 1);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_552_);
if (v_isSharedCheck_584_ == 0)
{
v___x_579_ = v___x_552_;
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_inc(v_a_576_);
lean_dec(v___x_552_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_a_576_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_a_577_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___boxed(lean_object* v_e_585_, lean_object* v_offset_586_, lean_object* v_f_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
uint8_t v_a_boxed_592_; lean_object* v_res_593_; 
v_a_boxed_592_ = lean_unbox(v_a_589_);
v_res_593_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild(v_e_585_, v_offset_586_, v_f_587_, v_a_588_, v_a_boxed_592_, v_a_590_, v_a_591_);
lean_dec_ref(v_a_590_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___boxed(lean_object* v_e_594_, lean_object* v_offset_595_, lean_object* v_fn_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
uint8_t v_a_boxed_601_; lean_object* v_res_602_; 
v_a_boxed_601_ = lean_unbox(v_a_598_);
v_res_602_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(v_e_594_, v_offset_595_, v_fn_596_, v_a_597_, v_a_boxed_601_, v_a_599_, v_a_600_);
lean_dec_ref(v_a_599_);
return v_res_602_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_replaceS_x27___closed__0(void){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_603_ = lean_box(0);
v___x_604_ = lean_unsigned_to_nat(16u);
v___x_605_ = lean_mk_array(v___x_604_, v___x_603_);
return v___x_605_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_replaceS_x27___closed__1(void){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_obj_once(&l_Lean_Meta_Sym_replaceS_x27___closed__0, &l_Lean_Meta_Sym_replaceS_x27___closed__0_once, _init_l_Lean_Meta_Sym_replaceS_x27___closed__0);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
lean_ctor_set(v___x_608_, 1, v___x_606_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS_x27(lean_object* v_e_609_, lean_object* v_f_610_, uint8_t v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_614_ = lean_unsigned_to_nat(0u);
v___x_615_ = lean_box(v_a_611_);
lean_inc_ref(v_f_610_);
lean_inc_ref(v_a_612_);
lean_inc_ref(v_e_609_);
v___x_616_ = lean_apply_5(v_f_610_, v_e_609_, v___x_614_, v___x_615_, v_a_612_, v_a_613_);
if (lean_ptr_tag(v___x_616_) == 0)
{
lean_object* v_a_617_; 
v_a_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_a_617_);
if (lean_obj_tag(v_a_617_) == 1)
{
lean_object* v_a_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_626_; 
lean_dec_ref(v_f_610_);
lean_dec_ref(v_e_609_);
v_a_618_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_626_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_626_ == 0)
{
lean_object* v_unused_627_; 
v_unused_627_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_627_);
v___x_620_ = v___x_616_;
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_a_618_);
lean_dec(v___x_616_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v_val_622_; lean_object* v___x_624_; 
v_val_622_ = lean_ctor_get(v_a_617_, 0);
lean_inc(v_val_622_);
lean_dec_ref_known(v_a_617_, 1);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 0, v_val_622_);
v___x_624_ = v___x_620_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_val_622_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_a_618_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
}
else
{
lean_dec(v_a_617_);
switch(lean_ptr_tag(v_e_609_))
{
case 9:
{
lean_object* v_a_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_635_; 
lean_dec_ref(v_f_610_);
v_a_628_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_635_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_636_);
v___x_630_ = v___x_616_;
v_isShared_631_ = v_isSharedCheck_635_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_a_628_);
lean_dec(v___x_616_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_635_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_633_; 
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 0, v_e_609_);
v___x_633_ = v___x_630_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_a_628_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
case 2:
{
lean_object* v_a_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_644_; 
lean_dec_ref(v_f_610_);
v_a_637_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_645_);
v___x_639_ = v___x_616_;
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_a_637_);
lean_dec(v___x_616_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v_e_609_);
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_a_637_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
case 0:
{
lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_653_; 
lean_dec_ref(v_f_610_);
v_a_646_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_653_ == 0)
{
lean_object* v_unused_654_; 
v_unused_654_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_654_);
v___x_648_ = v___x_616_;
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_dec(v___x_616_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_651_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v_e_609_);
v___x_651_ = v___x_648_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_a_646_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
case 1:
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec_ref(v_f_610_);
v_a_655_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_662_ == 0)
{
lean_object* v_unused_663_; 
v_unused_663_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_663_);
v___x_657_ = v___x_616_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_616_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 0, v_e_609_);
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
case 4:
{
lean_object* v_a_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_671_; 
lean_dec_ref(v_f_610_);
v_a_664_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_671_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; 
v_unused_672_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_672_);
v___x_666_ = v___x_616_;
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_a_664_);
lean_dec(v___x_616_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_669_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 0, v_e_609_);
v___x_669_ = v___x_666_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_a_664_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
}
case 3:
{
lean_object* v_a_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_680_; 
lean_dec_ref(v_f_610_);
v_a_673_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; 
v_unused_681_ = lean_ctor_get(v___x_616_, 0);
lean_dec(v_unused_681_);
v___x_675_ = v___x_616_;
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_a_673_);
lean_dec(v___x_616_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_678_; 
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 0, v_e_609_);
v___x_678_ = v___x_675_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_e_609_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_a_673_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
default: 
{
lean_object* v_a_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_a_682_ = lean_ctor_get(v___x_616_, 1);
lean_inc(v_a_682_);
lean_dec_ref_known(v___x_616_, 2);
v___x_683_ = lean_obj_once(&l_Lean_Meta_Sym_replaceS_x27___closed__1, &l_Lean_Meta_Sym_replaceS_x27___closed__1_once, _init_l_Lean_Meta_Sym_replaceS_x27___closed__1);
v___x_684_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(v_e_609_, v___x_614_, v_f_610_, v___x_683_, v_a_611_, v_a_612_, v_a_682_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_694_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_a_686_ = lean_ctor_get(v___x_684_, 1);
v_isSharedCheck_694_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_694_ == 0)
{
v___x_688_ = v___x_684_;
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v_fst_690_; lean_object* v___x_692_; 
v_fst_690_ = lean_ctor_get(v_a_685_, 0);
lean_inc(v_fst_690_);
lean_dec(v_a_685_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v_fst_690_);
v___x_692_ = v___x_688_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_fst_690_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_a_686_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
else
{
lean_object* v_a_695_; lean_object* v_a_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_703_; 
v_a_695_ = lean_ctor_get(v___x_684_, 0);
v_a_696_ = lean_ctor_get(v___x_684_, 1);
v_isSharedCheck_703_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_703_ == 0)
{
v___x_698_ = v___x_684_;
v_isShared_699_ = v_isSharedCheck_703_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_a_696_);
lean_inc(v_a_695_);
lean_dec(v___x_684_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_703_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_701_; 
if (v_isShared_699_ == 0)
{
v___x_701_ = v___x_698_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_a_695_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_a_696_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
return v___x_701_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_704_; lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_712_; 
lean_dec_ref(v_f_610_);
lean_dec_ref(v_e_609_);
v_a_704_ = lean_ctor_get(v___x_616_, 0);
v_a_705_ = lean_ctor_get(v___x_616_, 1);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_616_);
if (v_isSharedCheck_712_ == 0)
{
v___x_707_ = v___x_616_;
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_inc(v_a_704_);
lean_dec(v___x_616_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_a_704_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_a_705_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS_x27___boxed(lean_object* v_e_713_, lean_object* v_f_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
uint8_t v_a_boxed_718_; lean_object* v_res_719_; 
v_a_boxed_718_ = lean_unbox(v_a_715_);
v_res_719_ = l_Lean_Meta_Sym_replaceS_x27(v_e_713_, v_f_714_, v_a_boxed_718_, v_a_716_, v_a_717_);
lean_dec_ref(v_a_716_);
return v_res_719_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_replaceS___closed__0(void){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_720_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_replaceS___closed__3(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_723_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___closed__26));
v___x_724_ = lean_unsigned_to_nat(16u);
v___x_725_ = lean_unsigned_to_nat(62u);
v___x_726_ = ((lean_object*)(l_Lean_Meta_Sym_replaceS___closed__2));
v___x_727_ = ((lean_object*)(l_Lean_Meta_Sym_replaceS___closed__1));
v___x_728_ = l_mkPanicMessageWithDecl(v___x_727_, v___x_726_, v___x_725_, v___x_724_, v___x_723_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS(lean_object* v_e_729_, lean_object* v_f_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v_debug_740_; lean_object* v___x_741_; lean_object* v_env_742_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_738_ = lean_obj_once(&l_Lean_Meta_Sym_replaceS___closed__0, &l_Lean_Meta_Sym_replaceS___closed__0_once, _init_l_Lean_Meta_Sym_replaceS___closed__0);
v___x_739_ = lean_st_ref_get(v_a_732_);
v_debug_740_ = lean_ctor_get_uint8(v___x_739_, sizeof(void*)*13);
lean_dec(v___x_739_);
v___x_741_ = lean_st_ref_get(v_a_736_);
v_env_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_env_742_);
lean_dec(v___x_741_);
v___x_743_ = lean_box(v_debug_740_);
v___x_744_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_replaceS_x27___boxed), 5, 3);
lean_closure_set(v___x_744_, 0, v_e_729_);
lean_closure_set(v___x_744_, 1, v_f_730_);
lean_closure_set(v___x_744_, 2, v___x_743_);
v___x_745_ = 0;
v___x_746_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_746_, 0, v_env_742_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*1, v___x_745_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*1 + 1, v___x_745_);
v___x_747_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_744_, v___x_746_, v_a_732_);
if (lean_ptr_tag(v___x_747_) == 0)
{
lean_object* v_a_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_759_; 
v_a_748_ = lean_ctor_get(v___x_747_, 0);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_747_);
if (v_isSharedCheck_759_ == 0)
{
v___x_750_ = v___x_747_;
v_isShared_751_ = v_isSharedCheck_759_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_a_748_);
lean_dec(v___x_747_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_759_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
if (lean_obj_tag(v_a_748_) == 0)
{
lean_object* v___x_752_; lean_object* v___x_36__overap_753_; lean_object* v___x_754_; 
lean_dec_ref_known(v_a_748_, 1);
lean_del_object(v___x_750_);
v___x_752_ = lean_obj_once(&l_Lean_Meta_Sym_replaceS___closed__3, &l_Lean_Meta_Sym_replaceS___closed__3_once, _init_l_Lean_Meta_Sym_replaceS___closed__3);
v___x_36__overap_753_ = l_panic___redArg(v___x_738_, v___x_752_);
lean_inc(v_a_736_);
lean_inc_ref(v_a_735_);
lean_inc(v_a_734_);
lean_inc_ref(v_a_733_);
lean_inc(v_a_732_);
lean_inc_ref(v_a_731_);
v___x_754_ = lean_apply_7(v___x_36__overap_753_, v_a_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, lean_box(0));
return v___x_754_;
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; 
v_a_755_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_755_);
lean_dec_ref_known(v_a_748_, 1);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 0, v_a_755_);
v___x_757_ = v___x_750_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_a_755_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
}
}
else
{
lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
v_a_760_ = lean_ctor_get(v___x_747_, 0);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_747_);
if (v_isSharedCheck_767_ == 0)
{
v___x_762_ = v___x_747_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_dec(v___x_747_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_a_760_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_replaceS___boxed(lean_object* v_e_768_, lean_object* v_f_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Lean_Meta_Sym_replaceS(v_e_768_, v_f_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
return v_res_777_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_ReplaceS(builtin);
}
#ifdef __cplusplus
}
#endif
