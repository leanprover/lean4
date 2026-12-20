// Lean compiler output
// Module: Init.Data.List.Impl
// Imports: public import Init.Ext import Init.Data.Array.Bootstrap import Init.Data.Bool public import Init.Data.List.Lemmas import all Init.Data.List.Basic import Init.Data.Option.Lemmas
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
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_pop(lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_setTR___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_setTR___redArg___closed__0 = (const lean_object*)&l_List_setTR___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_setTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_setTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_reduceOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_List_reduceOption___redArg___closed__0 = (const lean_object*)&l_List_reduceOption___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_reduceOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_reduceOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_foldrTR___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__0 = (const lean_object*)&l_List_foldrTR___redArg___closed__0_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__1 = (const lean_object*)&l_List_foldrTR___redArg___closed__1_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__2 = (const lean_object*)&l_List_foldrTR___redArg___closed__2_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__3 = (const lean_object*)&l_List_foldrTR___redArg___closed__3_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__4 = (const lean_object*)&l_List_foldrTR___redArg___closed__4_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__5 = (const lean_object*)&l_List_foldrTR___redArg___closed__5_value;
static const lean_closure_object l_List_foldrTR___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldrTR___redArg___closed__6 = (const lean_object*)&l_List_foldrTR___redArg___closed__6_value;
static const lean_ctor_object l_List_foldrTR___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldrTR___redArg___closed__0_value),((lean_object*)&l_List_foldrTR___redArg___closed__1_value)}};
static const lean_object* l_List_foldrTR___redArg___closed__7 = (const lean_object*)&l_List_foldrTR___redArg___closed__7_value;
static const lean_ctor_object l_List_foldrTR___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldrTR___redArg___closed__7_value),((lean_object*)&l_List_foldrTR___redArg___closed__2_value),((lean_object*)&l_List_foldrTR___redArg___closed__3_value),((lean_object*)&l_List_foldrTR___redArg___closed__4_value),((lean_object*)&l_List_foldrTR___redArg___closed__5_value)}};
static const lean_object* l_List_foldrTR___redArg___closed__8 = (const lean_object*)&l_List_foldrTR___redArg___closed__8_value;
static const lean_ctor_object l_List_foldrTR___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldrTR___redArg___closed__8_value),((lean_object*)&l_List_foldrTR___redArg___closed__6_value)}};
static const lean_object* l_List_foldrTR___redArg___closed__9 = (const lean_object*)&l_List_foldrTR___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_List_foldrTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_sumTR___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_sumTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_sumTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_prodTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_prodTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_flatMapTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_flatMapTR(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_flattenTR___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_List_flattenTR___redArg___closed__0 = (const lean_object*)&l_List_flattenTR___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_flattenTR___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_flattenTR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_takeTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_takeTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_extractTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_extractTR___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_extractTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_extractTR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateLeftTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateLeftTR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateRightTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rotateRightTR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_takeWhileTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_takeWhileTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_dropLastTR___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_dropLastTR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findRev_x3fTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findRev_x3fTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replaceTR___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replaceTR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insertIdxTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insertIdxTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_erasePTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_erasePTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseIdxTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseIdxTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPermTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPermTR___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPermTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPermTR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithTR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipTR___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_List_zipTR___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_zipTR___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_zipTR___redArg___closed__0 = (const lean_object*)&l_List_zipTR___redArg___closed__0_value;
static const lean_array_object l_List_zipTR___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_zipTR___redArg___closed__1 = (const lean_object*)&l_List_zipTR___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_List_zipTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(lean_object*, lean_object*);
static const lean_ctor_object l_List_unzipTR___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_unzipTR___redArg___closed__0 = (const lean_object*)&l_List_unzipTR___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_unzipTR___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_unzipTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipIdxTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipIdxTR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intersperseTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intersperseTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intercalateTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intercalateTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_5_ == 0)
{
size_t v___x_6_; size_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_6_ = ((size_t)1ULL);
v___x_7_ = lean_usize_sub(v_i_2_, v___x_6_);
v___x_8_ = lean_array_uget_borrowed(v_as_1_, v___x_7_);
lean_inc(v___x_8_);
v___x_9_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v_b_4_);
v_i_2_ = v___x_7_;
v_b_4_ = v___x_9_;
goto _start;
}
else
{
return v_b_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg___boxed(lean_object* v_as_11_, lean_object* v_i_12_, lean_object* v_stop_13_, lean_object* v_b_14_){
_start:
{
size_t v_i_boxed_15_; size_t v_stop_boxed_16_; lean_object* v_res_17_; 
v_i_boxed_15_ = lean_unbox_usize(v_i_12_);
lean_dec(v_i_12_);
v_stop_boxed_16_ = lean_unbox_usize(v_stop_13_);
lean_dec(v_stop_13_);
v_res_17_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_as_11_, v_i_boxed_15_, v_stop_boxed_16_, v_b_14_);
lean_dec_ref(v_as_11_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(lean_object* v_l_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_){
_start:
{
if (lean_obj_tag(v_a_20_) == 0)
{
lean_dec_ref(v_a_22_);
lean_dec(v_a_21_);
lean_dec(v_a_19_);
lean_inc(v_l_18_);
return v_l_18_;
}
else
{
lean_object* v_head_23_; lean_object* v_tail_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_42_; 
v_head_23_ = lean_ctor_get(v_a_20_, 0);
v_tail_24_ = lean_ctor_get(v_a_20_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v_a_20_);
if (v_isSharedCheck_42_ == 0)
{
v___x_26_ = v_a_20_;
v_isShared_27_ = v_isSharedCheck_42_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_tail_24_);
lean_inc(v_head_23_);
lean_dec(v_a_20_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_42_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v_zero_28_; uint8_t v_isZero_29_; 
v_zero_28_ = lean_unsigned_to_nat(0u);
v_isZero_29_ = lean_nat_dec_eq(v_a_21_, v_zero_28_);
if (v_isZero_29_ == 1)
{
lean_object* v___x_31_; 
lean_dec(v_head_23_);
lean_dec(v_a_21_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 0, v_a_19_);
v___x_31_ = v___x_26_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_a_19_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_tail_24_);
v___x_31_ = v_reuseFailAlloc_37_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = lean_array_get_size(v_a_22_);
v___x_33_ = lean_nat_dec_lt(v_zero_28_, v___x_32_);
if (v___x_33_ == 0)
{
lean_dec_ref(v_a_22_);
return v___x_31_;
}
else
{
size_t v___x_34_; size_t v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_usize_of_nat(v___x_32_);
v___x_35_ = ((size_t)0ULL);
v___x_36_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_22_, v___x_34_, v___x_35_, v___x_31_);
lean_dec_ref(v_a_22_);
return v___x_36_;
}
}
}
else
{
lean_object* v_one_38_; lean_object* v_n_39_; lean_object* v___x_40_; 
lean_del_object(v___x_26_);
v_one_38_ = lean_unsigned_to_nat(1u);
v_n_39_ = lean_nat_sub(v_a_21_, v_one_38_);
lean_dec(v_a_21_);
v___x_40_ = lean_array_push(v_a_22_, v_head_23_);
v_a_20_ = v_tail_24_;
v_a_21_ = v_n_39_;
v_a_22_ = v___x_40_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___redArg___boxed(lean_object* v_l_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(v_l_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
lean_dec(v_l_43_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go(lean_object* v_00_u03b1_49_, lean_object* v_l_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(v_l_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go___boxed(lean_object* v_00_u03b1_56_, lean_object* v_l_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l___private_Init_Data_List_Impl_0__List_setTR_go(v_00_u03b1_56_, v_l_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
lean_dec(v_l_57_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0(lean_object* v_00_u03b1_63_, lean_object* v_as_64_, size_t v_i_65_, size_t v_stop_66_, lean_object* v_b_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_as_64_, v_i_65_, v_stop_66_, v_b_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___boxed(lean_object* v_00_u03b1_69_, lean_object* v_as_70_, lean_object* v_i_71_, lean_object* v_stop_72_, lean_object* v_b_73_){
_start:
{
size_t v_i_boxed_74_; size_t v_stop_boxed_75_; lean_object* v_res_76_; 
v_i_boxed_74_ = lean_unbox_usize(v_i_71_);
lean_dec(v_i_71_);
v_stop_boxed_75_ = lean_unbox_usize(v_stop_72_);
lean_dec(v_stop_72_);
v_res_76_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0(v_00_u03b1_69_, v_as_70_, v_i_boxed_74_, v_stop_boxed_75_, v_b_73_);
lean_dec_ref(v_as_70_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_List_setTR___redArg(lean_object* v_l_79_, lean_object* v_n_80_, lean_object* v_a_81_){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_79_);
v___x_83_ = l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(v_l_79_, v_a_81_, v_l_79_, v_n_80_, v___x_82_);
lean_dec(v_l_79_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_List_setTR(lean_object* v_00_u03b1_84_, lean_object* v_l_85_, lean_object* v_n_86_, lean_object* v_a_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_85_);
v___x_89_ = l___private_Init_Data_List_Impl_0__List_setTR_go___redArg(v_l_85_, v_a_87_, v_l_85_, v_n_86_, v___x_88_);
lean_dec(v_l_85_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___redArg(lean_object* v_f_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
if (lean_obj_tag(v_a_91_) == 0)
{
lean_object* v___x_93_; 
lean_dec_ref(v_f_90_);
v___x_93_ = lean_array_to_list(v_a_92_);
return v___x_93_;
}
else
{
lean_object* v_head_94_; lean_object* v_tail_95_; lean_object* v___x_96_; 
v_head_94_ = lean_ctor_get(v_a_91_, 0);
lean_inc(v_head_94_);
v_tail_95_ = lean_ctor_get(v_a_91_, 1);
lean_inc(v_tail_95_);
lean_dec_ref_known(v_a_91_, 2);
lean_inc_ref(v_f_90_);
v___x_96_ = lean_apply_1(v_f_90_, v_head_94_);
if (lean_obj_tag(v___x_96_) == 0)
{
v_a_91_ = v_tail_95_;
goto _start;
}
else
{
lean_object* v_val_98_; lean_object* v___x_99_; 
v_val_98_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_val_98_);
lean_dec_ref_known(v___x_96_, 1);
v___x_99_ = lean_array_push(v_a_92_, v_val_98_);
v_a_91_ = v_tail_95_;
v_a_92_ = v___x_99_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go(lean_object* v_00_u03b1_101_, lean_object* v_00_u03b2_102_, lean_object* v_f_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_List_filterMapTR_go___redArg(v_f_103_, v_a_104_, v_a_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR___redArg(lean_object* v_f_107_, lean_object* v_l_108_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_110_ = l_List_filterMapTR_go___redArg(v_f_107_, v_l_108_, v___x_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR(lean_object* v_00_u03b1_111_, lean_object* v_00_u03b2_112_, lean_object* v_f_113_, lean_object* v_l_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_116_ = l_List_filterMapTR_go___redArg(v_f_113_, v_l_114_, v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_List_reduceOption___redArg(lean_object* v_a_118_){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_119_ = ((lean_object*)(l_List_reduceOption___redArg___closed__0));
v___x_120_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_121_ = l_List_filterMapTR_go___redArg(v___x_119_, v_a_118_, v___x_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_List_reduceOption(lean_object* v_00_u03b1_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = ((lean_object*)(l_List_reduceOption___redArg___closed__0));
v___x_125_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_126_ = l_List_filterMapTR_go___redArg(v___x_124_, v_a_123_, v___x_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___redArg___lam__0(lean_object* v_f_127_, lean_object* v_x1_128_, lean_object* v_x2_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = lean_apply_2(v_f_127_, v_x1_128_, v_x2_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___redArg(lean_object* v_f_150_, lean_object* v_init_151_, lean_object* v_l_152_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_153_ = lean_array_mk(v_l_152_);
v___x_154_ = lean_array_get_size(v___x_153_);
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_157_ = lean_nat_dec_lt(v___x_155_, v___x_154_);
if (v___x_157_ == 0)
{
lean_dec_ref(v___x_153_);
lean_dec(v_f_150_);
return v_init_151_;
}
else
{
lean_object* v___f_158_; size_t v___x_159_; size_t v___x_160_; lean_object* v___x_161_; 
v___f_158_ = lean_alloc_closure((void*)(l_List_foldrTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_158_, 0, v_f_150_);
v___x_159_ = lean_usize_of_nat(v___x_154_);
v___x_160_ = ((size_t)0ULL);
v___x_161_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_156_, v___f_158_, v___x_153_, v___x_159_, v___x_160_, v_init_151_);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrTR(lean_object* v_00_u03b1_162_, lean_object* v_00_u03b2_163_, lean_object* v_f_164_, lean_object* v_init_165_, lean_object* v_l_166_){
_start:
{
lean_object* v___x_167_; 
v___x_167_ = l_List_foldrTR___redArg(v_f_164_, v_init_165_, v_l_166_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR___redArg___lam__0(lean_object* v_inst_168_, lean_object* v_x1_169_, lean_object* v_x2_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = lean_apply_2(v_inst_168_, v_x1_169_, v_x2_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR___redArg(lean_object* v_inst_172_, lean_object* v_inst_173_, lean_object* v_l_174_){
_start:
{
lean_object* v___f_175_; lean_object* v___x_176_; 
v___f_175_ = lean_alloc_closure((void*)(l_List_sumTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_175_, 0, v_inst_172_);
v___x_176_ = l_List_foldrTR___redArg(v___f_175_, v_inst_173_, v_l_174_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR(lean_object* v_00_u03b1_177_, lean_object* v_inst_178_, lean_object* v_inst_179_, lean_object* v_l_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = l_List_sumTR___redArg(v_inst_178_, v_inst_179_, v_l_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_List_prodTR___redArg(lean_object* v_inst_182_, lean_object* v_inst_183_, lean_object* v_l_184_){
_start:
{
lean_object* v___f_185_; lean_object* v___x_186_; 
v___f_185_ = lean_alloc_closure((void*)(l_List_sumTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_185_, 0, v_inst_182_);
v___x_186_ = l_List_foldrTR___redArg(v___f_185_, v_inst_183_, v_l_184_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_List_prodTR(lean_object* v_00_u03b1_187_, lean_object* v_inst_188_, lean_object* v_inst_189_, lean_object* v_l_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_List_prodTR___redArg(v_inst_188_, v_inst_189_, v_l_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___lam__0(lean_object* v_x_192_, lean_object* v_b_193_, lean_object* v_c_194_, lean_object* v_a_195_, lean_object* v_m_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = lean_apply_4(v_x_192_, v_b_193_, v_c_194_, v_a_195_, lean_box(0));
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(lean_object* v_x_198_, lean_object* v_as_199_, size_t v_i_200_, size_t v_stop_201_, lean_object* v_b_202_){
_start:
{
uint8_t v___x_203_; 
v___x_203_ = lean_usize_dec_eq(v_i_200_, v_stop_201_);
if (v___x_203_ == 0)
{
size_t v___x_204_; size_t v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_204_ = ((size_t)1ULL);
v___x_205_ = lean_usize_sub(v_i_200_, v___x_204_);
v___x_206_ = lean_array_uget_borrowed(v_as_199_, v___x_205_);
lean_inc(v_x_198_);
lean_inc(v___x_206_);
v___x_207_ = lean_apply_2(v_x_198_, v___x_206_, v_b_202_);
v_i_200_ = v___x_205_;
v_b_202_ = v___x_207_;
goto _start;
}
else
{
lean_dec(v_x_198_);
return v_b_202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg___boxed(lean_object* v_x_209_, lean_object* v_as_210_, lean_object* v_i_211_, lean_object* v_stop_212_, lean_object* v_b_213_){
_start:
{
size_t v_i_boxed_214_; size_t v_stop_boxed_215_; lean_object* v_res_216_; 
v_i_boxed_214_ = lean_unbox_usize(v_i_211_);
lean_dec(v_i_211_);
v_stop_boxed_215_ = lean_unbox_usize(v_stop_212_);
lean_dec(v_stop_212_);
v_res_216_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_209_, v_as_210_, v_i_boxed_214_, v_stop_boxed_215_, v_b_213_);
lean_dec_ref(v_as_210_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(lean_object* v_x_217_, lean_object* v_init_218_, lean_object* v_l_219_){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_220_ = lean_array_mk(v_l_219_);
v___x_221_ = lean_array_get_size(v___x_220_);
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = lean_nat_dec_lt(v___x_222_, v___x_221_);
if (v___x_223_ == 0)
{
lean_dec_ref(v___x_220_);
lean_dec(v_x_217_);
return v_init_218_;
}
else
{
size_t v___x_224_; size_t v___x_225_; lean_object* v___x_226_; 
v___x_224_ = lean_usize_of_nat(v___x_221_);
v___x_225_ = ((size_t)0ULL);
v___x_226_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_217_, v___x_220_, v___x_224_, v___x_225_, v_init_218_);
lean_dec_ref(v___x_220_);
return v___x_226_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg(lean_object* v_x_227_, lean_object* v_x_228_, lean_object* v_x_229_, lean_object* v_x_230_, lean_object* v_x_231_){
_start:
{
if (lean_obj_tag(v_x_227_) == 0)
{
lean_dec(v_x_231_);
lean_dec(v_x_229_);
lean_dec(v_x_228_);
lean_inc(v_x_230_);
return v_x_230_;
}
else
{
lean_object* v_head_232_; lean_object* v_tail_233_; lean_object* v___f_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v_head_232_ = lean_ctor_get(v_x_227_, 0);
lean_inc(v_head_232_);
v_tail_233_ = lean_ctor_get(v_x_227_, 1);
lean_inc_n(v_tail_233_, 2);
lean_dec_ref_known(v_x_227_, 2);
lean_inc(v_x_231_);
v___f_234_ = lean_alloc_closure((void*)(l_List_foldrRecOnImpl___redArg___lam__0), 5, 1);
lean_closure_set(v___f_234_, 0, v_x_231_);
lean_inc(v_x_229_);
lean_inc(v_x_228_);
v___x_235_ = l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(v_x_228_, v_x_229_, v_tail_233_);
v___x_236_ = l_List_foldrRecOnImpl___redArg(v_tail_233_, v_x_228_, v_x_229_, v_x_230_, v___f_234_);
v___x_237_ = lean_apply_4(v_x_231_, v___x_235_, v___x_236_, v_head_232_, lean_box(0));
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___boxed(lean_object* v_x_238_, lean_object* v_x_239_, lean_object* v_x_240_, lean_object* v_x_241_, lean_object* v_x_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_List_foldrRecOnImpl___redArg(v_x_238_, v_x_239_, v_x_240_, v_x_241_, v_x_242_);
lean_dec(v_x_241_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl(lean_object* v_00_u03b2_244_, lean_object* v_00_u03b1_245_, lean_object* v_motive_246_, lean_object* v_x_247_, lean_object* v_x_248_, lean_object* v_x_249_, lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
lean_object* v___x_252_; 
v___x_252_ = l_List_foldrRecOnImpl___redArg(v_x_247_, v_x_248_, v_x_249_, v_x_250_, v_x_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___boxed(lean_object* v_00_u03b2_253_, lean_object* v_00_u03b1_254_, lean_object* v_motive_255_, lean_object* v_x_256_, lean_object* v_x_257_, lean_object* v_x_258_, lean_object* v_x_259_, lean_object* v_x_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_List_foldrRecOnImpl(v_00_u03b2_253_, v_00_u03b1_254_, v_motive_255_, v_x_256_, v_x_257_, v_x_258_, v_x_259_, v_x_260_);
lean_dec(v_x_259_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0(lean_object* v_00_u03b1_262_, lean_object* v_00_u03b2_263_, lean_object* v_x_264_, lean_object* v_init_265_, lean_object* v_l_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(v_x_264_, v_init_265_, v_l_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0(lean_object* v_00_u03b1_268_, lean_object* v_00_u03b2_269_, lean_object* v_x_270_, lean_object* v_as_271_, size_t v_i_272_, size_t v_stop_273_, lean_object* v_b_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_270_, v_as_271_, v_i_272_, v_stop_273_, v_b_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___boxed(lean_object* v_00_u03b1_276_, lean_object* v_00_u03b2_277_, lean_object* v_x_278_, lean_object* v_as_279_, lean_object* v_i_280_, lean_object* v_stop_281_, lean_object* v_b_282_){
_start:
{
size_t v_i_boxed_283_; size_t v_stop_boxed_284_; lean_object* v_res_285_; 
v_i_boxed_283_ = lean_unbox_usize(v_i_280_);
lean_dec(v_i_280_);
v_stop_boxed_284_ = lean_unbox_usize(v_stop_281_);
lean_dec(v_stop_281_);
v_res_285_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0(v_00_u03b1_276_, v_00_u03b2_277_, v_x_278_, v_as_279_, v_i_boxed_283_, v_stop_boxed_284_, v_b_282_);
lean_dec_ref(v_as_279_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(lean_object* v_f_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
if (lean_obj_tag(v_a_287_) == 0)
{
lean_object* v___x_289_; 
lean_dec_ref(v_f_286_);
v___x_289_ = lean_array_to_list(v_a_288_);
return v___x_289_;
}
else
{
lean_object* v_head_290_; lean_object* v_tail_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_head_290_ = lean_ctor_get(v_a_287_, 0);
lean_inc(v_head_290_);
v_tail_291_ = lean_ctor_get(v_a_287_, 1);
lean_inc(v_tail_291_);
lean_dec_ref_known(v_a_287_, 2);
lean_inc_ref(v_f_286_);
v___x_292_ = lean_apply_1(v_f_286_, v_head_290_);
v___x_293_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_288_, v___x_292_);
v_a_287_ = v_tail_291_;
v_a_288_ = v___x_293_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_object* v_00_u03b1_295_, lean_object* v_00_u03b2_296_, lean_object* v_f_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_297_, v_a_298_, v_a_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_List_flatMapTR___redArg(lean_object* v_f_301_, lean_object* v_as_302_){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_304_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_301_, v_as_302_, v___x_303_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_List_flatMapTR(lean_object* v_00_u03b1_305_, lean_object* v_00_u03b2_306_, lean_object* v_f_307_, lean_object* v_as_308_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_310_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_307_, v_as_308_, v___x_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_List_flattenTR___redArg(lean_object* v_l_312_){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_313_ = ((lean_object*)(l_List_flattenTR___redArg___closed__0));
v___x_314_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_315_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v___x_313_, v_l_312_, v___x_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_List_flattenTR(lean_object* v_00_u03b1_316_, lean_object* v_l_317_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_318_ = ((lean_object*)(l_List_flattenTR___redArg___closed__0));
v___x_319_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_320_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v___x_318_, v_l_317_, v___x_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object* v_l_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
if (lean_obj_tag(v_a_322_) == 0)
{
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_inc(v_l_321_);
return v_l_321_;
}
else
{
lean_object* v_head_325_; lean_object* v_tail_326_; lean_object* v_zero_327_; uint8_t v_isZero_328_; 
v_head_325_ = lean_ctor_get(v_a_322_, 0);
lean_inc(v_head_325_);
v_tail_326_ = lean_ctor_get(v_a_322_, 1);
lean_inc(v_tail_326_);
lean_dec_ref_known(v_a_322_, 2);
v_zero_327_ = lean_unsigned_to_nat(0u);
v_isZero_328_ = lean_nat_dec_eq(v_a_323_, v_zero_327_);
if (v_isZero_328_ == 1)
{
lean_object* v___x_329_; 
lean_dec(v_tail_326_);
lean_dec(v_head_325_);
lean_dec(v_a_323_);
v___x_329_ = lean_array_to_list(v_a_324_);
return v___x_329_;
}
else
{
lean_object* v_one_330_; lean_object* v_n_331_; lean_object* v___x_332_; 
v_one_330_ = lean_unsigned_to_nat(1u);
v_n_331_ = lean_nat_sub(v_a_323_, v_one_330_);
lean_dec(v_a_323_);
v___x_332_ = lean_array_push(v_a_324_, v_head_325_);
v_a_322_ = v_tail_326_;
v_a_323_ = v_n_331_;
v_a_324_ = v___x_332_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg___boxed(lean_object* v_l_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_334_, v_a_335_, v_a_336_, v_a_337_);
lean_dec(v_l_334_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object* v_00_u03b1_339_, lean_object* v_l_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_340_, v_a_341_, v_a_342_, v_a_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___boxed(lean_object* v_00_u03b1_345_, lean_object* v_l_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(v_00_u03b1_345_, v_l_346_, v_a_347_, v_a_348_, v_a_349_);
lean_dec(v_l_346_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_List_takeTR___redArg(lean_object* v_n_351_, lean_object* v_l_352_){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_352_);
v___x_354_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_352_, v_l_352_, v_n_351_, v___x_353_);
lean_dec(v_l_352_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_List_takeTR(lean_object* v_00_u03b1_355_, lean_object* v_n_356_, lean_object* v_l_357_){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_357_);
v___x_359_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_357_, v_l_357_, v_n_356_, v___x_358_);
lean_dec(v_l_357_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___redArg(lean_object* v_l_360_, lean_object* v_start_361_, lean_object* v_stop_362_){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_363_ = lean_nat_sub(v_stop_362_, v_start_361_);
v___x_364_ = l_List_drop___redArg(v_start_361_, v_l_360_);
v___x_365_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v___x_364_);
v___x_366_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_364_, v___x_364_, v___x_363_, v___x_365_);
lean_dec(v___x_364_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___redArg___boxed(lean_object* v_l_367_, lean_object* v_start_368_, lean_object* v_stop_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_List_extractTR___redArg(v_l_367_, v_start_368_, v_stop_369_);
lean_dec(v_stop_369_);
lean_dec(v_l_367_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR(lean_object* v_00_u03b1_371_, lean_object* v_l_372_, lean_object* v_start_373_, lean_object* v_stop_374_){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_375_ = lean_nat_sub(v_stop_374_, v_start_373_);
v___x_376_ = l_List_drop___redArg(v_start_373_, v_l_372_);
v___x_377_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v___x_376_);
v___x_378_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_376_, v___x_376_, v___x_375_, v___x_377_);
lean_dec(v___x_376_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___boxed(lean_object* v_00_u03b1_379_, lean_object* v_l_380_, lean_object* v_start_381_, lean_object* v_stop_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_List_extractTR(v_00_u03b1_379_, v_l_380_, v_start_381_, v_stop_382_);
lean_dec(v_stop_382_);
lean_dec(v_l_380_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg(lean_object* v_xs_384_, lean_object* v_i_385_){
_start:
{
lean_object* v_len_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_len_386_ = l_List_lengthTR___redArg(v_xs_384_);
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = lean_nat_dec_le(v_len_386_, v___x_387_);
if (v___x_388_ == 0)
{
lean_object* v_i_389_; lean_object* v___x_390_; lean_object* v_ys_391_; lean_object* v_zs_392_; lean_object* v___x_393_; 
v_i_389_ = lean_nat_mod(v_i_385_, v_len_386_);
lean_dec(v_len_386_);
v___x_390_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_i_389_);
lean_inc(v_xs_384_);
v_ys_391_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_xs_384_, v_xs_384_, v_i_389_, v___x_390_);
v_zs_392_ = l_List_drop___redArg(v_i_389_, v_xs_384_);
lean_dec(v_xs_384_);
v___x_393_ = l_List_appendTR___redArg(v_zs_392_, v_ys_391_);
return v___x_393_;
}
else
{
lean_dec(v_len_386_);
return v_xs_384_;
}
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg___boxed(lean_object* v_xs_394_, lean_object* v_i_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_List_rotateLeftTR___redArg(v_xs_394_, v_i_395_);
lean_dec(v_i_395_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR(lean_object* v_00_u03b1_397_, lean_object* v_xs_398_, lean_object* v_i_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_List_rotateLeftTR___redArg(v_xs_398_, v_i_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___boxed(lean_object* v_00_u03b1_401_, lean_object* v_xs_402_, lean_object* v_i_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_List_rotateLeftTR(v_00_u03b1_401_, v_xs_402_, v_i_403_);
lean_dec(v_i_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg(lean_object* v_xs_405_, lean_object* v_i_406_){
_start:
{
lean_object* v_len_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v_len_407_ = l_List_lengthTR___redArg(v_xs_405_);
v___x_408_ = lean_unsigned_to_nat(1u);
v___x_409_ = lean_nat_dec_le(v_len_407_, v___x_408_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v_i_411_; lean_object* v___x_412_; lean_object* v_ys_413_; lean_object* v_zs_414_; lean_object* v___x_415_; 
v___x_410_ = lean_nat_mod(v_i_406_, v_len_407_);
v_i_411_ = lean_nat_sub(v_len_407_, v___x_410_);
lean_dec(v___x_410_);
lean_dec(v_len_407_);
v___x_412_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_i_411_);
lean_inc(v_xs_405_);
v_ys_413_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_xs_405_, v_xs_405_, v_i_411_, v___x_412_);
v_zs_414_ = l_List_drop___redArg(v_i_411_, v_xs_405_);
lean_dec(v_xs_405_);
v___x_415_ = l_List_appendTR___redArg(v_zs_414_, v_ys_413_);
return v___x_415_;
}
else
{
lean_dec(v_len_407_);
return v_xs_405_;
}
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg___boxed(lean_object* v_xs_416_, lean_object* v_i_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_List_rotateRightTR___redArg(v_xs_416_, v_i_417_);
lean_dec(v_i_417_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR(lean_object* v_00_u03b1_419_, lean_object* v_xs_420_, lean_object* v_i_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = l_List_rotateRightTR___redArg(v_xs_420_, v_i_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___boxed(lean_object* v_00_u03b1_423_, lean_object* v_xs_424_, lean_object* v_i_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_List_rotateRightTR(v_00_u03b1_423_, v_xs_424_, v_i_425_);
lean_dec(v_i_425_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(lean_object* v_p_427_, lean_object* v_l_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
if (lean_obj_tag(v_a_429_) == 0)
{
lean_dec_ref(v_a_430_);
lean_dec_ref(v_p_427_);
lean_inc(v_l_428_);
return v_l_428_;
}
else
{
lean_object* v_head_431_; lean_object* v_tail_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v_head_431_ = lean_ctor_get(v_a_429_, 0);
lean_inc_n(v_head_431_, 2);
v_tail_432_ = lean_ctor_get(v_a_429_, 1);
lean_inc(v_tail_432_);
lean_dec_ref_known(v_a_429_, 2);
lean_inc_ref(v_p_427_);
v___x_433_ = lean_apply_1(v_p_427_, v_head_431_);
v___x_434_ = lean_unbox(v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; 
lean_dec(v_tail_432_);
lean_dec(v_head_431_);
lean_dec_ref(v_p_427_);
v___x_435_ = lean_array_to_list(v_a_430_);
return v___x_435_;
}
else
{
lean_object* v___x_436_; 
v___x_436_ = lean_array_push(v_a_430_, v_head_431_);
v_a_429_ = v_tail_432_;
v_a_430_ = v___x_436_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg___boxed(lean_object* v_p_438_, lean_object* v_l_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_438_, v_l_439_, v_a_440_, v_a_441_);
lean_dec(v_l_439_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go(lean_object* v_00_u03b1_443_, lean_object* v_p_444_, lean_object* v_l_445_, lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_444_, v_l_445_, v_a_446_, v_a_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___boxed(lean_object* v_00_u03b1_449_, lean_object* v_p_450_, lean_object* v_l_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go(v_00_u03b1_449_, v_p_450_, v_l_451_, v_a_452_, v_a_453_);
lean_dec(v_l_451_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_List_takeWhileTR___redArg(lean_object* v_p_455_, lean_object* v_l_456_){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_456_);
v___x_458_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_455_, v_l_456_, v_l_456_, v___x_457_);
lean_dec(v_l_456_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_List_takeWhileTR(lean_object* v_00_u03b1_459_, lean_object* v_p_460_, lean_object* v_l_461_){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_461_);
v___x_463_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_460_, v_l_461_, v_l_461_, v___x_462_);
lean_dec(v_l_461_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_List_dropLastTR___redArg(lean_object* v_l_464_){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_465_ = lean_array_mk(v_l_464_);
v___x_466_ = lean_array_pop(v___x_465_);
v___x_467_ = lean_array_to_list(v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_List_dropLastTR(lean_object* v_00_u03b1_468_, lean_object* v_l_469_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_470_ = lean_array_mk(v_l_469_);
v___x_471_ = lean_array_pop(v___x_470_);
v___x_472_ = lean_array_to_list(v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(lean_object* v_p_473_, lean_object* v_x_474_){
_start:
{
if (lean_obj_tag(v_x_474_) == 0)
{
lean_object* v___x_475_; 
lean_dec_ref(v_p_473_);
v___x_475_ = lean_box(0);
return v___x_475_;
}
else
{
lean_object* v_head_476_; lean_object* v_tail_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v_head_476_ = lean_ctor_get(v_x_474_, 0);
lean_inc_n(v_head_476_, 2);
v_tail_477_ = lean_ctor_get(v_x_474_, 1);
lean_inc(v_tail_477_);
lean_dec_ref_known(v_x_474_, 2);
lean_inc_ref(v_p_473_);
v___x_478_ = lean_apply_1(v_p_473_, v_head_476_);
v___x_479_ = lean_unbox(v___x_478_);
if (v___x_479_ == 0)
{
lean_dec(v_head_476_);
v_x_474_ = v_tail_477_;
goto _start;
}
else
{
lean_object* v___x_481_; 
lean_dec(v_tail_477_);
lean_dec_ref(v_p_473_);
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v_head_476_);
return v___x_481_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findRev_x3fTR___redArg(lean_object* v_p_482_, lean_object* v_l_483_){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = l_List_reverse___redArg(v_l_483_);
v___x_485_ = l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(v_p_482_, v___x_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_List_findRev_x3fTR(lean_object* v_00_u03b1_486_, lean_object* v_p_487_, lean_object* v_l_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_List_findRev_x3fTR___redArg(v_p_487_, v_l_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0(lean_object* v_00_u03b1_490_, lean_object* v_p_491_, lean_object* v_x_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(v_p_491_, v_x_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(lean_object* v_f_494_, lean_object* v_x_495_){
_start:
{
if (lean_obj_tag(v_x_495_) == 0)
{
lean_object* v___x_496_; 
lean_dec_ref(v_f_494_);
v___x_496_ = lean_box(0);
return v___x_496_;
}
else
{
lean_object* v_head_497_; lean_object* v_tail_498_; lean_object* v___x_499_; 
v_head_497_ = lean_ctor_get(v_x_495_, 0);
lean_inc(v_head_497_);
v_tail_498_ = lean_ctor_get(v_x_495_, 1);
lean_inc(v_tail_498_);
lean_dec_ref_known(v_x_495_, 2);
lean_inc_ref(v_f_494_);
v___x_499_ = lean_apply_1(v_f_494_, v_head_497_);
if (lean_obj_tag(v___x_499_) == 0)
{
v_x_495_ = v_tail_498_;
goto _start;
}
else
{
lean_dec(v_tail_498_);
lean_dec_ref(v_f_494_);
return v___x_499_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR___redArg(lean_object* v_f_501_, lean_object* v_l_502_){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = l_List_reverse___redArg(v_l_502_);
v___x_504_ = l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(v_f_501_, v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR(lean_object* v_00_u03b1_505_, lean_object* v_00_u03b2_506_, lean_object* v_f_507_, lean_object* v_l_508_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l_List_findSomeRev_x3fTR___redArg(v_f_507_, v_l_508_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0(lean_object* v_00_u03b1_510_, lean_object* v_00_u03b2_511_, lean_object* v_f_512_, lean_object* v_x_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(v_f_512_, v_x_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___lam__0(lean_object* v_x1_515_, lean_object* v_x2_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_517_, 0, v_x1_515_);
lean_ctor_set(v___x_517_, 1, v_x2_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(lean_object* v_inst_519_, lean_object* v_l_520_, lean_object* v_b_521_, lean_object* v_c_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
if (lean_obj_tag(v_a_523_) == 0)
{
lean_dec_ref(v_a_524_);
lean_dec(v_c_522_);
lean_dec(v_b_521_);
lean_dec_ref(v_inst_519_);
lean_inc(v_l_520_);
return v_l_520_;
}
else
{
lean_object* v_head_525_; lean_object* v_tail_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_545_; 
v_head_525_ = lean_ctor_get(v_a_523_, 0);
v_tail_526_ = lean_ctor_get(v_a_523_, 1);
v_isSharedCheck_545_ = !lean_is_exclusive(v_a_523_);
if (v_isSharedCheck_545_ == 0)
{
v___x_528_ = v_a_523_;
v_isShared_529_ = v_isSharedCheck_545_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_tail_526_);
lean_inc(v_head_525_);
lean_dec(v_a_523_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_545_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; uint8_t v___x_531_; 
lean_inc_ref(v_inst_519_);
lean_inc(v_head_525_);
lean_inc(v_b_521_);
v___x_530_ = lean_apply_2(v_inst_519_, v_b_521_, v_head_525_);
v___x_531_ = lean_unbox(v___x_530_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; 
lean_del_object(v___x_528_);
v___x_532_ = lean_array_push(v_a_524_, v_head_525_);
v_a_523_ = v_tail_526_;
v_a_524_ = v___x_532_;
goto _start;
}
else
{
lean_object* v___x_535_; 
lean_dec(v_head_525_);
lean_dec(v_b_521_);
lean_dec_ref(v_inst_519_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v_c_522_);
v___x_535_ = v___x_528_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_c_522_);
lean_ctor_set(v_reuseFailAlloc_544_, 1, v_tail_526_);
v___x_535_ = v_reuseFailAlloc_544_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_536_ = lean_array_get_size(v_a_524_);
v___x_537_ = lean_unsigned_to_nat(0u);
v___x_538_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_539_ = lean_nat_dec_lt(v___x_537_, v___x_536_);
if (v___x_539_ == 0)
{
lean_dec_ref(v_a_524_);
return v___x_535_;
}
else
{
lean_object* v___f_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v___x_543_; 
v___f_540_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_541_ = lean_usize_of_nat(v___x_536_);
v___x_542_ = ((size_t)0ULL);
v___x_543_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_538_, v___f_540_, v_a_524_, v___x_541_, v___x_542_, v___x_535_);
return v___x_543_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___boxed(lean_object* v_inst_546_, lean_object* v_l_547_, lean_object* v_b_548_, lean_object* v_c_549_, lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_546_, v_l_547_, v_b_548_, v_c_549_, v_a_550_, v_a_551_);
lean_dec(v_l_547_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go(lean_object* v_00_u03b1_553_, lean_object* v_inst_554_, lean_object* v_l_555_, lean_object* v_b_556_, lean_object* v_c_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_554_, v_l_555_, v_b_556_, v_c_557_, v_a_558_, v_a_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___boxed(lean_object* v_00_u03b1_561_, lean_object* v_inst_562_, lean_object* v_l_563_, lean_object* v_b_564_, lean_object* v_c_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go(v_00_u03b1_561_, v_inst_562_, v_l_563_, v_b_564_, v_c_565_, v_a_566_, v_a_567_);
lean_dec(v_l_563_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_List_replaceTR___redArg(lean_object* v_inst_569_, lean_object* v_l_570_, lean_object* v_b_571_, lean_object* v_c_572_){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_570_);
v___x_574_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_569_, v_l_570_, v_b_571_, v_c_572_, v_l_570_, v___x_573_);
lean_dec(v_l_570_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_List_replaceTR(lean_object* v_00_u03b1_575_, lean_object* v_inst_576_, lean_object* v_l_577_, lean_object* v_b_578_, lean_object* v_c_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_577_);
v___x_581_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_576_, v_l_577_, v_b_578_, v_c_579_, v_l_577_, v___x_580_);
lean_dec(v_l_577_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(lean_object* v_f_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
if (lean_obj_tag(v_a_583_) == 0)
{
lean_object* v___x_586_; 
lean_dec(v_a_584_);
lean_dec(v_f_582_);
v___x_586_ = lean_array_to_list(v_a_585_);
return v___x_586_;
}
else
{
lean_object* v_head_587_; lean_object* v_tail_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_607_; 
v_head_587_ = lean_ctor_get(v_a_583_, 0);
v_tail_588_ = lean_ctor_get(v_a_583_, 1);
v_isSharedCheck_607_ = !lean_is_exclusive(v_a_583_);
if (v_isSharedCheck_607_ == 0)
{
v___x_590_ = v_a_583_;
v_isShared_591_ = v_isSharedCheck_607_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_tail_588_);
lean_inc(v_head_587_);
lean_dec(v_a_583_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_607_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v_zero_592_; uint8_t v_isZero_593_; 
v_zero_592_ = lean_unsigned_to_nat(0u);
v_isZero_593_ = lean_nat_dec_eq(v_a_584_, v_zero_592_);
if (v_isZero_593_ == 1)
{
lean_object* v___x_594_; lean_object* v___x_596_; 
lean_dec(v_a_584_);
v___x_594_ = lean_apply_1(v_f_582_, v_head_587_);
if (v_isShared_591_ == 0)
{
lean_ctor_set(v___x_590_, 0, v___x_594_);
v___x_596_ = v___x_590_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_594_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_tail_588_);
v___x_596_ = v_reuseFailAlloc_602_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_597_ = lean_array_get_size(v_a_585_);
v___x_598_ = lean_nat_dec_lt(v_zero_592_, v___x_597_);
if (v___x_598_ == 0)
{
lean_dec_ref(v_a_585_);
return v___x_596_;
}
else
{
size_t v___x_599_; size_t v___x_600_; lean_object* v___x_601_; 
v___x_599_ = lean_usize_of_nat(v___x_597_);
v___x_600_ = ((size_t)0ULL);
v___x_601_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_585_, v___x_599_, v___x_600_, v___x_596_);
lean_dec_ref(v_a_585_);
return v___x_601_;
}
}
}
else
{
lean_object* v_one_603_; lean_object* v_n_604_; lean_object* v___x_605_; 
lean_del_object(v___x_590_);
v_one_603_ = lean_unsigned_to_nat(1u);
v_n_604_ = lean_nat_sub(v_a_584_, v_one_603_);
lean_dec(v_a_584_);
v___x_605_ = lean_array_push(v_a_585_, v_head_587_);
v_a_583_ = v_tail_588_;
v_a_584_ = v_n_604_;
v_a_585_ = v___x_605_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go(lean_object* v_00_u03b1_608_, lean_object* v_f_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(v_f_609_, v_a_610_, v_a_611_, v_a_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTR___redArg(lean_object* v_l_614_, lean_object* v_i_615_, lean_object* v_f_616_){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_618_ = l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(v_f_616_, v_l_614_, v_i_615_, v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTR(lean_object* v_00_u03b1_619_, lean_object* v_l_620_, lean_object* v_i_621_, lean_object* v_f_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = l_List_modifyTR___redArg(v_l_620_, v_i_621_, v_f_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v_zero_628_; uint8_t v_isZero_629_; 
v_zero_628_ = lean_unsigned_to_nat(0u);
v_isZero_629_ = lean_nat_dec_eq(v_a_625_, v_zero_628_);
if (v_isZero_629_ == 1)
{
lean_object* v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; 
lean_dec(v_a_625_);
v___x_630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_630_, 0, v_a_624_);
lean_ctor_set(v___x_630_, 1, v_a_626_);
v___x_631_ = lean_array_get_size(v_a_627_);
v___x_632_ = lean_nat_dec_lt(v_zero_628_, v___x_631_);
if (v___x_632_ == 0)
{
lean_dec_ref(v_a_627_);
return v___x_630_;
}
else
{
size_t v___x_633_; size_t v___x_634_; lean_object* v___x_635_; 
v___x_633_ = lean_usize_of_nat(v___x_631_);
v___x_634_ = ((size_t)0ULL);
v___x_635_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_627_, v___x_633_, v___x_634_, v___x_630_);
lean_dec_ref(v_a_627_);
return v___x_635_;
}
}
else
{
if (lean_obj_tag(v_a_626_) == 0)
{
lean_object* v___x_636_; 
lean_dec(v_a_625_);
lean_dec(v_a_624_);
v___x_636_ = lean_array_to_list(v_a_627_);
return v___x_636_;
}
else
{
lean_object* v_head_637_; lean_object* v_tail_638_; lean_object* v_one_639_; lean_object* v_n_640_; lean_object* v___x_641_; 
v_head_637_ = lean_ctor_get(v_a_626_, 0);
lean_inc(v_head_637_);
v_tail_638_ = lean_ctor_get(v_a_626_, 1);
lean_inc(v_tail_638_);
lean_dec_ref_known(v_a_626_, 2);
v_one_639_ = lean_unsigned_to_nat(1u);
v_n_640_ = lean_nat_sub(v_a_625_, v_one_639_);
lean_dec(v_a_625_);
v___x_641_ = lean_array_push(v_a_627_, v_head_637_);
v_a_625_ = v_n_640_;
v_a_626_ = v_tail_638_;
v_a_627_ = v___x_641_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go(lean_object* v_00_u03b1_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_644_, v_a_645_, v_a_646_, v_a_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_List_insertIdxTR___redArg(lean_object* v_l_649_, lean_object* v_n_650_, lean_object* v_a_651_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_653_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_651_, v_n_650_, v_l_649_, v___x_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_List_insertIdxTR(lean_object* v_00_u03b1_654_, lean_object* v_l_655_, lean_object* v_n_656_, lean_object* v_a_657_){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_658_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_659_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_657_, v_n_656_, v_l_655_, v___x_658_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(lean_object* v_inst_660_, lean_object* v_l_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
if (lean_obj_tag(v_a_663_) == 0)
{
lean_dec_ref(v_a_664_);
lean_dec(v_a_662_);
lean_dec_ref(v_inst_660_);
lean_inc(v_l_661_);
return v_l_661_;
}
else
{
lean_object* v_head_665_; lean_object* v_tail_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v_head_665_ = lean_ctor_get(v_a_663_, 0);
lean_inc_n(v_head_665_, 2);
v_tail_666_ = lean_ctor_get(v_a_663_, 1);
lean_inc(v_tail_666_);
lean_dec_ref_known(v_a_663_, 2);
lean_inc_ref(v_inst_660_);
lean_inc(v_a_662_);
v___x_667_ = lean_apply_2(v_inst_660_, v_head_665_, v_a_662_);
v___x_668_ = lean_unbox(v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
v___x_669_ = lean_array_push(v_a_664_, v_head_665_);
v_a_663_ = v_tail_666_;
v_a_664_ = v___x_669_;
goto _start;
}
else
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___x_674_; 
lean_dec(v_head_665_);
lean_dec(v_a_662_);
lean_dec_ref(v_inst_660_);
v___x_671_ = lean_array_get_size(v_a_664_);
v___x_672_ = lean_unsigned_to_nat(0u);
v___x_673_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_674_ = lean_nat_dec_lt(v___x_672_, v___x_671_);
if (v___x_674_ == 0)
{
lean_dec_ref(v_a_664_);
return v_tail_666_;
}
else
{
lean_object* v___f_675_; size_t v___x_676_; size_t v___x_677_; lean_object* v___x_678_; 
v___f_675_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_676_ = lean_usize_of_nat(v___x_671_);
v___x_677_ = ((size_t)0ULL);
v___x_678_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_673_, v___f_675_, v_a_664_, v___x_676_, v___x_677_, v_tail_666_);
return v___x_678_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg___boxed(lean_object* v_inst_679_, lean_object* v_l_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_679_, v_l_680_, v_a_681_, v_a_682_, v_a_683_);
lean_dec(v_l_680_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go(lean_object* v_00_u03b1_685_, lean_object* v_inst_686_, lean_object* v_l_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_686_, v_l_687_, v_a_688_, v_a_689_, v_a_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___boxed(lean_object* v_00_u03b1_692_, lean_object* v_inst_693_, lean_object* v_l_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go(v_00_u03b1_692_, v_inst_693_, v_l_694_, v_a_695_, v_a_696_, v_a_697_);
lean_dec(v_l_694_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_List_eraseTR___redArg(lean_object* v_inst_699_, lean_object* v_l_700_, lean_object* v_a_701_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_700_);
v___x_703_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_699_, v_l_700_, v_a_701_, v_l_700_, v___x_702_);
lean_dec(v_l_700_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_List_eraseTR(lean_object* v_00_u03b1_704_, lean_object* v_inst_705_, lean_object* v_l_706_, lean_object* v_a_707_){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_706_);
v___x_709_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_705_, v_l_706_, v_a_707_, v_l_706_, v___x_708_);
lean_dec(v_l_706_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(lean_object* v_p_710_, lean_object* v_l_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
if (lean_obj_tag(v_a_712_) == 0)
{
lean_dec_ref(v_a_713_);
lean_dec_ref(v_p_710_);
lean_inc(v_l_711_);
return v_l_711_;
}
else
{
lean_object* v_head_714_; lean_object* v_tail_715_; lean_object* v___x_716_; uint8_t v___x_717_; 
v_head_714_ = lean_ctor_get(v_a_712_, 0);
lean_inc_n(v_head_714_, 2);
v_tail_715_ = lean_ctor_get(v_a_712_, 1);
lean_inc(v_tail_715_);
lean_dec_ref_known(v_a_712_, 2);
lean_inc_ref(v_p_710_);
v___x_716_ = lean_apply_1(v_p_710_, v_head_714_);
v___x_717_ = lean_unbox(v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; 
v___x_718_ = lean_array_push(v_a_713_, v_head_714_);
v_a_712_ = v_tail_715_;
v_a_713_ = v___x_718_;
goto _start;
}
else
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; uint8_t v___x_723_; 
lean_dec(v_head_714_);
lean_dec_ref(v_p_710_);
v___x_720_ = lean_array_get_size(v_a_713_);
v___x_721_ = lean_unsigned_to_nat(0u);
v___x_722_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_723_ = lean_nat_dec_lt(v___x_721_, v___x_720_);
if (v___x_723_ == 0)
{
lean_dec_ref(v_a_713_);
return v_tail_715_;
}
else
{
lean_object* v___f_724_; size_t v___x_725_; size_t v___x_726_; lean_object* v___x_727_; 
v___f_724_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_725_ = lean_usize_of_nat(v___x_720_);
v___x_726_ = ((size_t)0ULL);
v___x_727_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_722_, v___f_724_, v_a_713_, v___x_725_, v___x_726_, v_tail_715_);
return v___x_727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg___boxed(lean_object* v_p_728_, lean_object* v_l_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_728_, v_l_729_, v_a_730_, v_a_731_);
lean_dec(v_l_729_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go(lean_object* v_00_u03b1_733_, lean_object* v_p_734_, lean_object* v_l_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_734_, v_l_735_, v_a_736_, v_a_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___boxed(lean_object* v_00_u03b1_739_, lean_object* v_p_740_, lean_object* v_l_741_, lean_object* v_a_742_, lean_object* v_a_743_){
_start:
{
lean_object* v_res_744_; 
v_res_744_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go(v_00_u03b1_739_, v_p_740_, v_l_741_, v_a_742_, v_a_743_);
lean_dec(v_l_741_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_List_erasePTR___redArg(lean_object* v_p_745_, lean_object* v_l_746_){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_746_);
v___x_748_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_745_, v_l_746_, v_l_746_, v___x_747_);
lean_dec(v_l_746_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_List_erasePTR(lean_object* v_00_u03b1_749_, lean_object* v_p_750_, lean_object* v_l_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_751_);
v___x_753_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_750_, v_l_751_, v_l_751_, v___x_752_);
lean_dec(v_l_751_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(lean_object* v_l_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
if (lean_obj_tag(v_a_755_) == 0)
{
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_inc(v_l_754_);
return v_l_754_;
}
else
{
lean_object* v_head_758_; lean_object* v_tail_759_; lean_object* v_zero_760_; uint8_t v_isZero_761_; 
v_head_758_ = lean_ctor_get(v_a_755_, 0);
lean_inc(v_head_758_);
v_tail_759_ = lean_ctor_get(v_a_755_, 1);
lean_inc(v_tail_759_);
lean_dec_ref_known(v_a_755_, 2);
v_zero_760_ = lean_unsigned_to_nat(0u);
v_isZero_761_ = lean_nat_dec_eq(v_a_756_, v_zero_760_);
if (v_isZero_761_ == 1)
{
lean_object* v___x_762_; uint8_t v___x_763_; 
lean_dec(v_head_758_);
lean_dec(v_a_756_);
v___x_762_ = lean_array_get_size(v_a_757_);
v___x_763_ = lean_nat_dec_lt(v_zero_760_, v___x_762_);
if (v___x_763_ == 0)
{
lean_dec_ref(v_a_757_);
return v_tail_759_;
}
else
{
size_t v___x_764_; size_t v___x_765_; lean_object* v___x_766_; 
v___x_764_ = lean_usize_of_nat(v___x_762_);
v___x_765_ = ((size_t)0ULL);
v___x_766_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_757_, v___x_764_, v___x_765_, v_tail_759_);
lean_dec_ref(v_a_757_);
return v___x_766_;
}
}
else
{
lean_object* v_one_767_; lean_object* v_n_768_; lean_object* v___x_769_; 
v_one_767_ = lean_unsigned_to_nat(1u);
v_n_768_ = lean_nat_sub(v_a_756_, v_one_767_);
lean_dec(v_a_756_);
v___x_769_ = lean_array_push(v_a_757_, v_head_758_);
v_a_755_ = v_tail_759_;
v_a_756_ = v_n_768_;
v_a_757_ = v___x_769_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg___boxed(lean_object* v_l_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_771_, v_a_772_, v_a_773_, v_a_774_);
lean_dec(v_l_771_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_object* v_00_u03b1_776_, lean_object* v_l_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_777_, v_a_778_, v_a_779_, v_a_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___boxed(lean_object* v_00_u03b1_782_, lean_object* v_l_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(v_00_u03b1_782_, v_l_783_, v_a_784_, v_a_785_, v_a_786_);
lean_dec(v_l_783_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_List_eraseIdxTR___redArg(lean_object* v_l_788_, lean_object* v_n_789_){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_788_);
v___x_791_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_788_, v_l_788_, v_n_789_, v___x_790_);
lean_dec(v_l_788_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_List_eraseIdxTR(lean_object* v_00_u03b1_792_, lean_object* v_l_793_, lean_object* v_n_794_){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_793_);
v___x_796_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_793_, v_l_793_, v_n_794_, v___x_795_);
lean_dec(v_l_793_);
return v___x_796_;
}
}
LEAN_EXPORT uint8_t l_List_isPermTR___redArg(lean_object* v_inst_797_, lean_object* v_x_798_, lean_object* v_x_799_){
_start:
{
if (lean_obj_tag(v_x_798_) == 0)
{
uint8_t v___x_800_; 
lean_dec_ref(v_inst_797_);
v___x_800_ = l_List_isEmpty___redArg(v_x_799_);
lean_dec(v_x_799_);
return v___x_800_;
}
else
{
lean_object* v_head_801_; lean_object* v_tail_802_; uint8_t v___x_803_; 
v_head_801_ = lean_ctor_get(v_x_798_, 0);
lean_inc_n(v_head_801_, 2);
v_tail_802_ = lean_ctor_get(v_x_798_, 1);
lean_inc(v_tail_802_);
lean_dec_ref_known(v_x_798_, 2);
lean_inc(v_x_799_);
lean_inc_ref(v_inst_797_);
v___x_803_ = l_List_elem___redArg(v_inst_797_, v_head_801_, v_x_799_);
if (v___x_803_ == 0)
{
lean_dec(v_tail_802_);
lean_dec(v_head_801_);
lean_dec(v_x_799_);
lean_dec_ref(v_inst_797_);
return v___x_803_;
}
else
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_x_799_);
lean_inc_ref(v_inst_797_);
v___x_805_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_797_, v_x_799_, v_head_801_, v_x_799_, v___x_804_);
lean_dec(v_x_799_);
v_x_798_ = v_tail_802_;
v_x_799_ = v___x_805_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPermTR___redArg___boxed(lean_object* v_inst_807_, lean_object* v_x_808_, lean_object* v_x_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_List_isPermTR___redArg(v_inst_807_, v_x_808_, v_x_809_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT uint8_t l_List_isPermTR(lean_object* v_00_u03b1_812_, lean_object* v_inst_813_, lean_object* v_x_814_, lean_object* v_x_815_){
_start:
{
uint8_t v___x_816_; 
v___x_816_ = l_List_isPermTR___redArg(v_inst_813_, v_x_814_, v_x_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_List_isPermTR___boxed(lean_object* v_00_u03b1_817_, lean_object* v_inst_818_, lean_object* v_x_819_, lean_object* v_x_820_){
_start:
{
uint8_t v_res_821_; lean_object* v_r_822_; 
v_res_821_ = l_List_isPermTR(v_00_u03b1_817_, v_inst_818_, v_x_819_, v_x_820_);
v_r_822_ = lean_box(v_res_821_);
return v_r_822_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(lean_object* v_f_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
if (lean_obj_tag(v_a_824_) == 0)
{
lean_object* v___x_827_; 
lean_dec(v_a_825_);
lean_dec(v_f_823_);
v___x_827_ = lean_array_to_list(v_a_826_);
return v___x_827_;
}
else
{
if (lean_obj_tag(v_a_825_) == 0)
{
lean_object* v___x_828_; 
lean_dec_ref_known(v_a_824_, 2);
lean_dec(v_f_823_);
v___x_828_ = lean_array_to_list(v_a_826_);
return v___x_828_;
}
else
{
lean_object* v_head_829_; lean_object* v_tail_830_; lean_object* v_head_831_; lean_object* v_tail_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_head_829_ = lean_ctor_get(v_a_824_, 0);
lean_inc(v_head_829_);
v_tail_830_ = lean_ctor_get(v_a_824_, 1);
lean_inc(v_tail_830_);
lean_dec_ref_known(v_a_824_, 2);
v_head_831_ = lean_ctor_get(v_a_825_, 0);
lean_inc(v_head_831_);
v_tail_832_ = lean_ctor_get(v_a_825_, 1);
lean_inc(v_tail_832_);
lean_dec_ref_known(v_a_825_, 2);
lean_inc(v_f_823_);
v___x_833_ = lean_apply_2(v_f_823_, v_head_829_, v_head_831_);
v___x_834_ = lean_array_push(v_a_826_, v___x_833_);
v_a_824_ = v_tail_830_;
v_a_825_ = v_tail_832_;
v_a_826_ = v___x_834_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object* v_00_u03b1_836_, lean_object* v_00_u03b2_837_, lean_object* v_00_u03b3_838_, lean_object* v_f_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_839_, v_a_840_, v_a_841_, v_a_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithTR___redArg(lean_object* v_f_844_, lean_object* v_as_845_, lean_object* v_bs_846_){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_847_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_848_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_844_, v_as_845_, v_bs_846_, v___x_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithTR(lean_object* v_00_u03b1_849_, lean_object* v_00_u03b2_850_, lean_object* v_00_u03b3_851_, lean_object* v_f_852_, lean_object* v_as_853_, lean_object* v_bs_854_){
_start:
{
lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_855_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_856_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_852_, v_as_853_, v_bs_854_, v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_List_zipTR___redArg___lam__0(lean_object* v_fst_857_, lean_object* v_snd_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_859_, 0, v_fst_857_);
lean_ctor_set(v___x_859_, 1, v_snd_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_List_zipTR___redArg(lean_object* v_xs_863_, lean_object* v_ys_864_){
_start:
{
lean_object* v___f_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___f_865_ = ((lean_object*)(l_List_zipTR___redArg___closed__0));
v___x_866_ = ((lean_object*)(l_List_zipTR___redArg___closed__1));
v___x_867_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v___f_865_, v_xs_863_, v_ys_864_, v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_List_zipTR(lean_object* v_00_u03b1_868_, lean_object* v_00_u03b2_869_, lean_object* v_xs_870_, lean_object* v_ys_871_){
_start:
{
lean_object* v___f_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___f_872_ = ((lean_object*)(l_List_zipTR___redArg___closed__0));
v___x_873_ = ((lean_object*)(l_List_zipTR___redArg___closed__1));
v___x_874_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v___f_872_, v_xs_870_, v_ys_871_, v___x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(lean_object* v_as_875_, size_t v_i_876_, size_t v_stop_877_, lean_object* v_b_878_){
_start:
{
uint8_t v___x_879_; 
v___x_879_ = lean_usize_dec_eq(v_i_876_, v_stop_877_);
if (v___x_879_ == 0)
{
size_t v___x_880_; size_t v___x_881_; lean_object* v___x_882_; lean_object* v_fst_883_; lean_object* v_snd_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_902_; 
v___x_880_ = ((size_t)1ULL);
v___x_881_ = lean_usize_sub(v_i_876_, v___x_880_);
v___x_882_ = lean_array_uget(v_as_875_, v___x_881_);
v_fst_883_ = lean_ctor_get(v___x_882_, 0);
v_snd_884_ = lean_ctor_get(v___x_882_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_882_);
if (v_isSharedCheck_902_ == 0)
{
v___x_886_ = v___x_882_;
v_isShared_887_ = v_isSharedCheck_902_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_snd_884_);
lean_inc(v_fst_883_);
lean_dec(v___x_882_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_902_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v_fst_888_; lean_object* v_snd_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_901_; 
v_fst_888_ = lean_ctor_get(v_b_878_, 0);
v_snd_889_ = lean_ctor_get(v_b_878_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_b_878_);
if (v_isSharedCheck_901_ == 0)
{
v___x_891_ = v_b_878_;
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_snd_889_);
lean_inc(v_fst_888_);
lean_dec(v_b_878_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_887_ == 0)
{
lean_ctor_set_tag(v___x_886_, 1);
lean_ctor_set(v___x_886_, 1, v_fst_888_);
v___x_894_ = v___x_886_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_fst_883_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_fst_888_);
v___x_894_ = v_reuseFailAlloc_900_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_895_, 0, v_snd_884_);
lean_ctor_set(v___x_895_, 1, v_snd_889_);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 1, v___x_895_);
lean_ctor_set(v___x_891_, 0, v___x_894_);
v___x_897_ = v___x_891_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_894_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_895_);
v___x_897_ = v_reuseFailAlloc_899_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
v_i_876_ = v___x_881_;
v_b_878_ = v___x_897_;
goto _start;
}
}
}
}
}
else
{
return v_b_878_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg___boxed(lean_object* v_as_903_, lean_object* v_i_904_, lean_object* v_stop_905_, lean_object* v_b_906_){
_start:
{
size_t v_i_boxed_907_; size_t v_stop_boxed_908_; lean_object* v_res_909_; 
v_i_boxed_907_ = lean_unbox_usize(v_i_904_);
lean_dec(v_i_904_);
v_stop_boxed_908_ = lean_unbox_usize(v_stop_905_);
lean_dec(v_stop_905_);
v_res_909_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v_as_903_, v_i_boxed_907_, v_stop_boxed_908_, v_b_906_);
lean_dec_ref(v_as_903_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(lean_object* v_init_910_, lean_object* v_l_911_){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
v___x_912_ = lean_array_mk(v_l_911_);
v___x_913_ = lean_array_get_size(v___x_912_);
v___x_914_ = lean_unsigned_to_nat(0u);
v___x_915_ = lean_nat_dec_lt(v___x_914_, v___x_913_);
if (v___x_915_ == 0)
{
lean_dec_ref(v___x_912_);
return v_init_910_;
}
else
{
size_t v___x_916_; size_t v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_usize_of_nat(v___x_913_);
v___x_917_ = ((size_t)0ULL);
v___x_918_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v___x_912_, v___x_916_, v___x_917_, v_init_910_);
lean_dec_ref(v___x_912_);
return v___x_918_;
}
}
}
LEAN_EXPORT lean_object* l_List_unzipTR___redArg(lean_object* v_l_921_){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l_List_unzipTR___redArg___closed__0));
v___x_923_ = l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(v___x_922_, v_l_921_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_List_unzipTR(lean_object* v_00_u03b1_924_, lean_object* v_00_u03b2_925_, lean_object* v_l_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_List_unzipTR___redArg(v_l_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0(lean_object* v_00_u03b1_928_, lean_object* v_00_u03b2_929_, lean_object* v_init_930_, lean_object* v_l_931_){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(v_init_930_, v_l_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0(lean_object* v_00_u03b1_933_, lean_object* v_00_u03b2_934_, lean_object* v_as_935_, size_t v_i_936_, size_t v_stop_937_, lean_object* v_b_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v_as_935_, v_i_936_, v_stop_937_, v_b_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___boxed(lean_object* v_00_u03b1_940_, lean_object* v_00_u03b2_941_, lean_object* v_as_942_, lean_object* v_i_943_, lean_object* v_stop_944_, lean_object* v_b_945_){
_start:
{
size_t v_i_boxed_946_; size_t v_stop_boxed_947_; lean_object* v_res_948_; 
v_i_boxed_946_ = lean_unbox_usize(v_i_943_);
lean_dec(v_i_943_);
v_stop_boxed_947_ = lean_unbox_usize(v_stop_944_);
lean_dec(v_stop_944_);
v_res_948_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0(v_00_u03b1_940_, v_00_u03b2_941_, v_as_942_, v_i_boxed_946_, v_stop_boxed_947_, v_b_945_);
lean_dec_ref(v_as_942_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(lean_object* v_as_949_, size_t v_i_950_, size_t v_stop_951_, lean_object* v_b_952_){
_start:
{
uint8_t v___x_953_; 
v___x_953_ = lean_usize_dec_eq(v_i_950_, v_stop_951_);
if (v___x_953_ == 0)
{
lean_object* v_fst_954_; lean_object* v_snd_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_970_; 
v_fst_954_ = lean_ctor_get(v_b_952_, 0);
v_snd_955_ = lean_ctor_get(v_b_952_, 1);
v_isSharedCheck_970_ = !lean_is_exclusive(v_b_952_);
if (v_isSharedCheck_970_ == 0)
{
v___x_957_ = v_b_952_;
v_isShared_958_ = v_isSharedCheck_970_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_snd_955_);
lean_inc(v_fst_954_);
lean_dec(v_b_952_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_970_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
size_t v___x_959_; size_t v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_965_; 
v___x_959_ = ((size_t)1ULL);
v___x_960_ = lean_usize_sub(v_i_950_, v___x_959_);
v___x_961_ = lean_array_uget_borrowed(v_as_949_, v___x_960_);
v___x_962_ = lean_unsigned_to_nat(1u);
v___x_963_ = lean_nat_sub(v_fst_954_, v___x_962_);
lean_dec(v_fst_954_);
lean_inc(v___x_963_);
lean_inc(v___x_961_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v___x_963_);
lean_ctor_set(v___x_957_, 0, v___x_961_);
v___x_965_ = v___x_957_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_961_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v___x_963_);
v___x_965_ = v_reuseFailAlloc_969_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
lean_ctor_set(v___x_966_, 1, v_snd_955_);
v___x_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_963_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v_i_950_ = v___x_960_;
v_b_952_ = v___x_967_;
goto _start;
}
}
}
else
{
return v_b_952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg___boxed(lean_object* v_as_971_, lean_object* v_i_972_, lean_object* v_stop_973_, lean_object* v_b_974_){
_start:
{
size_t v_i_boxed_975_; size_t v_stop_boxed_976_; lean_object* v_res_977_; 
v_i_boxed_975_ = lean_unbox_usize(v_i_972_);
lean_dec(v_i_972_);
v_stop_boxed_976_ = lean_unbox_usize(v_stop_973_);
lean_dec(v_stop_973_);
v_res_977_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_971_, v_i_boxed_975_, v_stop_boxed_976_, v_b_974_);
lean_dec_ref(v_as_971_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg(lean_object* v_l_978_, lean_object* v_n_979_){
_start:
{
lean_object* v_as_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v_as_980_ = lean_array_mk(v_l_978_);
v___x_981_ = lean_array_get_size(v_as_980_);
v___x_982_ = lean_box(0);
v___x_983_ = lean_unsigned_to_nat(0u);
v___x_984_ = lean_nat_dec_lt(v___x_983_, v___x_981_);
if (v___x_984_ == 0)
{
lean_dec_ref(v_as_980_);
return v___x_982_;
}
else
{
lean_object* v___x_985_; lean_object* v___x_986_; size_t v___x_987_; size_t v___x_988_; lean_object* v___x_989_; lean_object* v_snd_990_; 
v___x_985_ = lean_nat_add(v_n_979_, v___x_981_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
lean_ctor_set(v___x_986_, 1, v___x_982_);
v___x_987_ = lean_usize_of_nat(v___x_981_);
v___x_988_ = ((size_t)0ULL);
v___x_989_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_980_, v___x_987_, v___x_988_, v___x_986_);
lean_dec_ref(v_as_980_);
v_snd_990_ = lean_ctor_get(v___x_989_, 1);
lean_inc(v_snd_990_);
lean_dec_ref(v___x_989_);
return v_snd_990_;
}
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg___boxed(lean_object* v_l_991_, lean_object* v_n_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_List_zipIdxTR___redArg(v_l_991_, v_n_992_);
lean_dec(v_n_992_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR(lean_object* v_00_u03b1_994_, lean_object* v_l_995_, lean_object* v_n_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_List_zipIdxTR___redArg(v_l_995_, v_n_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___boxed(lean_object* v_00_u03b1_998_, lean_object* v_l_999_, lean_object* v_n_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_List_zipIdxTR(v_00_u03b1_998_, v_l_999_, v_n_1000_);
lean_dec(v_n_1000_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0(lean_object* v_00_u03b1_1002_, lean_object* v_as_1003_, size_t v_i_1004_, size_t v_stop_1005_, lean_object* v_b_1006_){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_1003_, v_i_1004_, v_stop_1005_, v_b_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___boxed(lean_object* v_00_u03b1_1008_, lean_object* v_as_1009_, lean_object* v_i_1010_, lean_object* v_stop_1011_, lean_object* v_b_1012_){
_start:
{
size_t v_i_boxed_1013_; size_t v_stop_boxed_1014_; lean_object* v_res_1015_; 
v_i_boxed_1013_ = lean_unbox_usize(v_i_1010_);
lean_dec(v_i_1010_);
v_stop_boxed_1014_ = lean_unbox_usize(v_stop_1011_);
lean_dec(v_stop_1011_);
v_res_1015_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0(v_00_u03b1_1008_, v_as_1009_, v_i_boxed_1013_, v_stop_boxed_1014_, v_b_1012_);
lean_dec_ref(v_as_1009_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(lean_object* v_sep_1016_, lean_object* v_as_1017_, size_t v_i_1018_, size_t v_stop_1019_, lean_object* v_b_1020_){
_start:
{
uint8_t v___x_1021_; 
v___x_1021_ = lean_usize_dec_eq(v_i_1018_, v_stop_1019_);
if (v___x_1021_ == 0)
{
size_t v___x_1022_; size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1022_ = ((size_t)1ULL);
v___x_1023_ = lean_usize_sub(v_i_1018_, v___x_1022_);
v___x_1024_ = lean_array_uget_borrowed(v_as_1017_, v___x_1023_);
lean_inc(v___x_1024_);
v___x_1025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
lean_ctor_set(v___x_1025_, 1, v_b_1020_);
lean_inc(v_sep_1016_);
v___x_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1026_, 0, v_sep_1016_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v_i_1018_ = v___x_1023_;
v_b_1020_ = v___x_1026_;
goto _start;
}
else
{
lean_dec(v_sep_1016_);
return v_b_1020_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg___boxed(lean_object* v_sep_1028_, lean_object* v_as_1029_, lean_object* v_i_1030_, lean_object* v_stop_1031_, lean_object* v_b_1032_){
_start:
{
size_t v_i_boxed_1033_; size_t v_stop_boxed_1034_; lean_object* v_res_1035_; 
v_i_boxed_1033_ = lean_unbox_usize(v_i_1030_);
lean_dec(v_i_1030_);
v_stop_boxed_1034_ = lean_unbox_usize(v_stop_1031_);
lean_dec(v_stop_1031_);
v_res_1035_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1028_, v_as_1029_, v_i_boxed_1033_, v_stop_boxed_1034_, v_b_1032_);
lean_dec_ref(v_as_1029_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(lean_object* v_sep_1036_, lean_object* v_init_1037_, lean_object* v_l_1038_){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1039_ = lean_array_mk(v_l_1038_);
v___x_1040_ = lean_array_get_size(v___x_1039_);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_nat_dec_lt(v___x_1041_, v___x_1040_);
if (v___x_1042_ == 0)
{
lean_dec_ref(v___x_1039_);
lean_dec(v_sep_1036_);
return v_init_1037_;
}
else
{
size_t v___x_1043_; size_t v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = lean_usize_of_nat(v___x_1040_);
v___x_1044_ = ((size_t)0ULL);
v___x_1045_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1036_, v___x_1039_, v___x_1043_, v___x_1044_, v_init_1037_);
lean_dec_ref(v___x_1039_);
return v___x_1045_;
}
}
}
LEAN_EXPORT lean_object* l_List_intersperseTR___redArg(lean_object* v_sep_1046_, lean_object* v_x_1047_){
_start:
{
if (lean_obj_tag(v_x_1047_) == 0)
{
lean_dec(v_sep_1046_);
return v_x_1047_;
}
else
{
lean_object* v_tail_1048_; 
v_tail_1048_ = lean_ctor_get(v_x_1047_, 1);
lean_inc(v_tail_1048_);
if (lean_obj_tag(v_tail_1048_) == 0)
{
lean_dec(v_sep_1046_);
return v_x_1047_;
}
else
{
lean_object* v_head_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1068_; 
v_head_1049_ = lean_ctor_get(v_x_1047_, 0);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_x_1047_);
if (v_isSharedCheck_1068_ == 0)
{
lean_object* v_unused_1069_; 
v_unused_1069_ = lean_ctor_get(v_x_1047_, 1);
lean_dec(v_unused_1069_);
v___x_1051_ = v_x_1047_;
v_isShared_1052_ = v_isSharedCheck_1068_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_head_1049_);
lean_dec(v_x_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1068_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v_head_1053_; lean_object* v_tail_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1067_; 
v_head_1053_ = lean_ctor_get(v_tail_1048_, 0);
v_tail_1054_ = lean_ctor_get(v_tail_1048_, 1);
v_isSharedCheck_1067_ = !lean_is_exclusive(v_tail_1048_);
if (v_isSharedCheck_1067_ == 0)
{
v___x_1056_ = v_tail_1048_;
v_isShared_1057_ = v_isSharedCheck_1067_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_tail_1054_);
lean_inc(v_head_1053_);
lean_dec(v_tail_1048_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1067_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1058_ = lean_box(0);
lean_inc(v_sep_1046_);
v___x_1059_ = l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(v_sep_1046_, v___x_1058_, v_tail_1054_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v___x_1059_);
v___x_1061_ = v___x_1056_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_head_1053_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1063_; 
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 1, v___x_1061_);
lean_ctor_set(v___x_1051_, 0, v_sep_1046_);
v___x_1063_ = v___x_1051_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_sep_1046_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v___x_1061_);
v___x_1063_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1064_, 0, v_head_1049_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
return v___x_1064_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_intersperseTR(lean_object* v_00_u03b1_1070_, lean_object* v_sep_1071_, lean_object* v_x_1072_){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = l_List_intersperseTR___redArg(v_sep_1071_, v_x_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0(lean_object* v_00_u03b1_1074_, lean_object* v_sep_1075_, lean_object* v_init_1076_, lean_object* v_l_1077_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(v_sep_1075_, v_init_1076_, v_l_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(lean_object* v_00_u03b1_1079_, lean_object* v_sep_1080_, lean_object* v_as_1081_, size_t v_i_1082_, size_t v_stop_1083_, lean_object* v_b_1084_){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1080_, v_as_1081_, v_i_1082_, v_stop_1083_, v_b_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1086_, lean_object* v_sep_1087_, lean_object* v_as_1088_, lean_object* v_i_1089_, lean_object* v_stop_1090_, lean_object* v_b_1091_){
_start:
{
size_t v_i_boxed_1092_; size_t v_stop_boxed_1093_; lean_object* v_res_1094_; 
v_i_boxed_1092_ = lean_unbox_usize(v_i_1089_);
lean_dec(v_i_1089_);
v_stop_boxed_1093_ = lean_unbox_usize(v_stop_1090_);
lean_dec(v_stop_1090_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(v_00_u03b1_1086_, v_sep_1087_, v_as_1088_, v_i_boxed_1092_, v_stop_boxed_1093_, v_b_1091_);
lean_dec_ref(v_as_1088_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(lean_object* v_sep_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_){
_start:
{
if (lean_obj_tag(v_a_1097_) == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1099_ = lean_array_get_size(v_a_1098_);
v___x_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = lean_nat_dec_lt(v___x_1100_, v___x_1099_);
if (v___x_1101_ == 0)
{
lean_dec_ref(v_a_1098_);
return v_a_1096_;
}
else
{
size_t v___x_1102_; size_t v___x_1103_; lean_object* v___x_1104_; 
v___x_1102_ = lean_usize_of_nat(v___x_1099_);
v___x_1103_ = ((size_t)0ULL);
v___x_1104_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_1098_, v___x_1102_, v___x_1103_, v_a_1096_);
lean_dec_ref(v_a_1098_);
return v___x_1104_;
}
}
else
{
lean_object* v_head_1105_; lean_object* v_tail_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v_head_1105_ = lean_ctor_get(v_a_1097_, 0);
lean_inc(v_head_1105_);
v_tail_1106_ = lean_ctor_get(v_a_1097_, 1);
lean_inc(v_tail_1106_);
lean_dec_ref_known(v_a_1097_, 2);
v___x_1107_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1098_, v_a_1096_);
v___x_1108_ = l_Array_append___redArg(v___x_1107_, v_sep_1095_);
v_a_1096_ = v_head_1105_;
v_a_1097_ = v_tail_1106_;
v_a_1098_ = v___x_1108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg___boxed(lean_object* v_sep_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v_sep_1110_, v_a_1111_, v_a_1112_, v_a_1113_);
lean_dec_ref(v_sep_1110_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go(lean_object* v_00_u03b1_1115_, lean_object* v_sep_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v_sep_1116_, v_a_1117_, v_a_1118_, v_a_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___boxed(lean_object* v_00_u03b1_1121_, lean_object* v_sep_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go(v_00_u03b1_1121_, v_sep_1122_, v_a_1123_, v_a_1124_, v_a_1125_);
lean_dec_ref(v_sep_1122_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_List_intercalateTR___redArg(lean_object* v_sep_1127_, lean_object* v_x_1128_){
_start:
{
if (lean_obj_tag(v_x_1128_) == 0)
{
lean_object* v___x_1129_; 
lean_dec(v_sep_1127_);
v___x_1129_ = lean_box(0);
return v___x_1129_;
}
else
{
lean_object* v_tail_1130_; 
v_tail_1130_ = lean_ctor_get(v_x_1128_, 1);
if (lean_obj_tag(v_tail_1130_) == 0)
{
lean_object* v_head_1131_; 
lean_dec(v_sep_1127_);
v_head_1131_ = lean_ctor_get(v_x_1128_, 0);
lean_inc(v_head_1131_);
lean_dec_ref_known(v_x_1128_, 2);
return v_head_1131_;
}
else
{
lean_object* v_head_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
lean_inc_ref(v_tail_1130_);
v_head_1132_ = lean_ctor_get(v_x_1128_, 0);
lean_inc(v_head_1132_);
lean_dec_ref_known(v_x_1128_, 2);
v___x_1133_ = lean_array_mk(v_sep_1127_);
v___x_1134_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_1135_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v___x_1133_, v_head_1132_, v_tail_1130_, v___x_1134_);
lean_dec_ref(v___x_1133_);
return v___x_1135_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_intercalateTR(lean_object* v_00_u03b1_1136_, lean_object* v_sep_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_List_intercalateTR___redArg(v_sep_1137_, v_x_1138_);
return v___x_1139_;
}
}
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Impl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Impl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Impl(builtin);
}
#ifdef __cplusplus
}
#endif
