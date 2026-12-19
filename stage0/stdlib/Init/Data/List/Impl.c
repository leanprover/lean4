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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_getLast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_getLast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_foldrRecOnImpl_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_foldrRecOnImpl_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_dropLastTR___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_dropLastTR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findRev_x3fTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findRev_x3fTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findSome_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findSome_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replace_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replace_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insertIdxTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insertIdxTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdx_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdx_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPermTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPermTR___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPermTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPermTR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_reverseAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_reverseAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_isPermTR_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_isPermTR_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithTR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findIdx_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findIdx_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intersperseTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intersperseTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intersperseTR_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intersperseTR_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_dropLast_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_dropLast_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intercalateTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_intercalateTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go_match__1_splitter___redArg(lean_object* v_x_90_, lean_object* v_x_91_, lean_object* v_x_92_, lean_object* v_h__1_93_, lean_object* v_h__2_94_, lean_object* v_h__3_95_){
_start:
{
if (lean_obj_tag(v_x_90_) == 0)
{
lean_object* v___x_96_; 
lean_dec(v_h__3_95_);
lean_dec(v_h__2_94_);
v___x_96_ = lean_apply_2(v_h__1_93_, v_x_91_, v_x_92_);
return v___x_96_;
}
else
{
lean_object* v_head_97_; lean_object* v_tail_98_; lean_object* v_zero_99_; uint8_t v_isZero_100_; 
lean_dec(v_h__1_93_);
v_head_97_ = lean_ctor_get(v_x_90_, 0);
lean_inc(v_head_97_);
v_tail_98_ = lean_ctor_get(v_x_90_, 1);
lean_inc(v_tail_98_);
lean_dec_ref_known(v_x_90_, 2);
v_zero_99_ = lean_unsigned_to_nat(0u);
v_isZero_100_ = lean_nat_dec_eq(v_x_91_, v_zero_99_);
if (v_isZero_100_ == 1)
{
lean_object* v___x_101_; 
lean_dec(v_h__3_95_);
lean_dec(v_x_91_);
v___x_101_ = lean_apply_3(v_h__2_94_, v_head_97_, v_tail_98_, v_x_92_);
return v___x_101_;
}
else
{
lean_object* v_one_102_; lean_object* v_n_103_; lean_object* v___x_104_; 
lean_dec(v_h__2_94_);
v_one_102_ = lean_unsigned_to_nat(1u);
v_n_103_ = lean_nat_sub(v_x_91_, v_one_102_);
lean_dec(v_x_91_);
v___x_104_ = lean_apply_4(v_h__3_95_, v_head_97_, v_tail_98_, v_n_103_, v_x_92_);
return v___x_104_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_setTR_go_match__1_splitter(lean_object* v_00_u03b1_105_, lean_object* v_motive_106_, lean_object* v_x_107_, lean_object* v_x_108_, lean_object* v_x_109_, lean_object* v_h__1_110_, lean_object* v_h__2_111_, lean_object* v_h__3_112_){
_start:
{
if (lean_obj_tag(v_x_107_) == 0)
{
lean_object* v___x_113_; 
lean_dec(v_h__3_112_);
lean_dec(v_h__2_111_);
v___x_113_ = lean_apply_2(v_h__1_110_, v_x_108_, v_x_109_);
return v___x_113_;
}
else
{
lean_object* v_head_114_; lean_object* v_tail_115_; lean_object* v_zero_116_; uint8_t v_isZero_117_; 
lean_dec(v_h__1_110_);
v_head_114_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_head_114_);
v_tail_115_ = lean_ctor_get(v_x_107_, 1);
lean_inc(v_tail_115_);
lean_dec_ref_known(v_x_107_, 2);
v_zero_116_ = lean_unsigned_to_nat(0u);
v_isZero_117_ = lean_nat_dec_eq(v_x_108_, v_zero_116_);
if (v_isZero_117_ == 1)
{
lean_object* v___x_118_; 
lean_dec(v_h__3_112_);
lean_dec(v_x_108_);
v___x_118_ = lean_apply_3(v_h__2_111_, v_head_114_, v_tail_115_, v_x_109_);
return v___x_118_;
}
else
{
lean_object* v_one_119_; lean_object* v_n_120_; lean_object* v___x_121_; 
lean_dec(v_h__2_111_);
v_one_119_ = lean_unsigned_to_nat(1u);
v_n_120_ = lean_nat_sub(v_x_108_, v_one_119_);
lean_dec(v_x_108_);
v___x_121_ = lean_apply_4(v_h__3_112_, v_head_114_, v_tail_115_, v_n_120_, v_x_109_);
return v___x_121_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___redArg(lean_object* v_f_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
if (lean_obj_tag(v_a_123_) == 0)
{
lean_object* v___x_125_; 
lean_dec_ref(v_f_122_);
v___x_125_ = lean_array_to_list(v_a_124_);
return v___x_125_;
}
else
{
lean_object* v_head_126_; lean_object* v_tail_127_; lean_object* v___x_128_; 
v_head_126_ = lean_ctor_get(v_a_123_, 0);
lean_inc(v_head_126_);
v_tail_127_ = lean_ctor_get(v_a_123_, 1);
lean_inc(v_tail_127_);
lean_dec_ref_known(v_a_123_, 2);
lean_inc_ref(v_f_122_);
v___x_128_ = lean_apply_1(v_f_122_, v_head_126_);
if (lean_obj_tag(v___x_128_) == 0)
{
v_a_123_ = v_tail_127_;
goto _start;
}
else
{
lean_object* v_val_130_; lean_object* v___x_131_; 
v_val_130_ = lean_ctor_get(v___x_128_, 0);
lean_inc(v_val_130_);
lean_dec_ref_known(v___x_128_, 1);
v___x_131_ = lean_array_push(v_a_124_, v_val_130_);
v_a_123_ = v_tail_127_;
v_a_124_ = v___x_131_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go(lean_object* v_00_u03b1_133_, lean_object* v_00_u03b2_134_, lean_object* v_f_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_List_filterMapTR_go___redArg(v_f_135_, v_a_136_, v_a_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR___redArg(lean_object* v_f_139_, lean_object* v_l_140_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_142_ = l_List_filterMapTR_go___redArg(v_f_139_, v_l_140_, v___x_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR(lean_object* v_00_u03b1_143_, lean_object* v_00_u03b2_144_, lean_object* v_f_145_, lean_object* v_l_146_){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_148_ = l_List_filterMapTR_go___redArg(v_f_145_, v_l_146_, v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__3_splitter___redArg(lean_object* v_x_149_, lean_object* v_x_150_, lean_object* v_h__1_151_, lean_object* v_h__2_152_){
_start:
{
if (lean_obj_tag(v_x_149_) == 0)
{
lean_object* v___x_153_; 
lean_dec(v_h__2_152_);
v___x_153_ = lean_apply_1(v_h__1_151_, v_x_150_);
return v___x_153_;
}
else
{
lean_object* v_head_154_; lean_object* v_tail_155_; lean_object* v___x_156_; 
lean_dec(v_h__1_151_);
v_head_154_ = lean_ctor_get(v_x_149_, 0);
lean_inc(v_head_154_);
v_tail_155_ = lean_ctor_get(v_x_149_, 1);
lean_inc(v_tail_155_);
lean_dec_ref_known(v_x_149_, 2);
v___x_156_ = lean_apply_3(v_h__2_152_, v_head_154_, v_tail_155_, v_x_150_);
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__3_splitter(lean_object* v_00_u03b1_157_, lean_object* v_00_u03b2_158_, lean_object* v_motive_159_, lean_object* v_x_160_, lean_object* v_x_161_, lean_object* v_h__1_162_, lean_object* v_h__2_163_){
_start:
{
if (lean_obj_tag(v_x_160_) == 0)
{
lean_object* v___x_164_; 
lean_dec(v_h__2_163_);
v___x_164_ = lean_apply_1(v_h__1_162_, v_x_161_);
return v___x_164_;
}
else
{
lean_object* v_head_165_; lean_object* v_tail_166_; lean_object* v___x_167_; 
lean_dec(v_h__1_162_);
v_head_165_ = lean_ctor_get(v_x_160_, 0);
lean_inc(v_head_165_);
v_tail_166_ = lean_ctor_get(v_x_160_, 1);
lean_inc(v_tail_166_);
lean_dec_ref_known(v_x_160_, 2);
v___x_167_ = lean_apply_3(v_h__2_163_, v_head_165_, v_tail_166_, v_x_161_);
return v___x_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_getLast_x3f_match__1_splitter___redArg(lean_object* v_x_168_, lean_object* v_h__1_169_, lean_object* v_h__2_170_){
_start:
{
if (lean_obj_tag(v_x_168_) == 0)
{
lean_object* v___x_171_; lean_object* v___x_172_; 
lean_dec(v_h__2_170_);
v___x_171_ = lean_box(0);
v___x_172_ = lean_apply_1(v_h__1_169_, v___x_171_);
return v___x_172_;
}
else
{
lean_object* v_head_173_; lean_object* v_tail_174_; lean_object* v___x_175_; 
lean_dec(v_h__1_169_);
v_head_173_ = lean_ctor_get(v_x_168_, 0);
lean_inc(v_head_173_);
v_tail_174_ = lean_ctor_get(v_x_168_, 1);
lean_inc(v_tail_174_);
lean_dec_ref_known(v_x_168_, 2);
v___x_175_ = lean_apply_2(v_h__2_170_, v_head_173_, v_tail_174_);
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_getLast_x3f_match__1_splitter(lean_object* v_00_u03b1_176_, lean_object* v_motive_177_, lean_object* v_x_178_, lean_object* v_h__1_179_, lean_object* v_h__2_180_){
_start:
{
if (lean_obj_tag(v_x_178_) == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v_h__2_180_);
v___x_181_ = lean_box(0);
v___x_182_ = lean_apply_1(v_h__1_179_, v___x_181_);
return v___x_182_;
}
else
{
lean_object* v_head_183_; lean_object* v_tail_184_; lean_object* v___x_185_; 
lean_dec(v_h__1_179_);
v_head_183_ = lean_ctor_get(v_x_178_, 0);
lean_inc(v_head_183_);
v_tail_184_ = lean_ctor_get(v_x_178_, 1);
lean_inc(v_tail_184_);
lean_dec_ref_known(v_x_178_, 2);
v___x_185_ = lean_apply_2(v_h__2_180_, v_head_183_, v_tail_184_);
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__1_splitter___redArg(lean_object* v_x_186_, lean_object* v_h__1_187_, lean_object* v_h__2_188_){
_start:
{
if (lean_obj_tag(v_x_186_) == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_dec(v_h__2_188_);
v___x_189_ = lean_box(0);
v___x_190_ = lean_apply_1(v_h__1_187_, v___x_189_);
return v___x_190_;
}
else
{
lean_object* v_val_191_; lean_object* v___x_192_; 
lean_dec(v_h__1_187_);
v_val_191_ = lean_ctor_get(v_x_186_, 0);
lean_inc(v_val_191_);
lean_dec_ref_known(v_x_186_, 1);
v___x_192_ = lean_apply_1(v_h__2_188_, v_val_191_);
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filterMapTR_go_match__1_splitter(lean_object* v_00_u03b2_193_, lean_object* v_motive_194_, lean_object* v_x_195_, lean_object* v_h__1_196_, lean_object* v_h__2_197_){
_start:
{
if (lean_obj_tag(v_x_195_) == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec(v_h__2_197_);
v___x_198_ = lean_box(0);
v___x_199_ = lean_apply_1(v_h__1_196_, v___x_198_);
return v___x_199_;
}
else
{
lean_object* v_val_200_; lean_object* v___x_201_; 
lean_dec(v_h__1_196_);
v_val_200_ = lean_ctor_get(v_x_195_, 0);
lean_inc(v_val_200_);
lean_dec_ref_known(v_x_195_, 1);
v___x_201_ = lean_apply_1(v_h__2_197_, v_val_200_);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_List_reduceOption___redArg(lean_object* v_a_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = ((lean_object*)(l_List_reduceOption___redArg___closed__0));
v___x_205_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_206_ = l_List_filterMapTR_go___redArg(v___x_204_, v_a_203_, v___x_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_List_reduceOption(lean_object* v_00_u03b1_207_, lean_object* v_a_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_209_ = ((lean_object*)(l_List_reduceOption___redArg___closed__0));
v___x_210_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_211_ = l_List_filterMapTR_go___redArg(v___x_209_, v_a_208_, v___x_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___redArg___lam__0(lean_object* v_f_212_, lean_object* v_x1_213_, lean_object* v_x2_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = lean_apply_2(v_f_212_, v_x1_213_, v_x2_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___redArg(lean_object* v_f_235_, lean_object* v_init_236_, lean_object* v_l_237_){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_238_ = lean_array_mk(v_l_237_);
v___x_239_ = lean_array_get_size(v___x_238_);
v___x_240_ = lean_unsigned_to_nat(0u);
v___x_241_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_242_ = lean_nat_dec_lt(v___x_240_, v___x_239_);
if (v___x_242_ == 0)
{
lean_dec_ref(v___x_238_);
lean_dec(v_f_235_);
return v_init_236_;
}
else
{
lean_object* v___f_243_; size_t v___x_244_; size_t v___x_245_; lean_object* v___x_246_; 
v___f_243_ = lean_alloc_closure((void*)(l_List_foldrTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_243_, 0, v_f_235_);
v___x_244_ = lean_usize_of_nat(v___x_239_);
v___x_245_ = ((size_t)0ULL);
v___x_246_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_241_, v___f_243_, v___x_238_, v___x_244_, v___x_245_, v_init_236_);
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrTR(lean_object* v_00_u03b1_247_, lean_object* v_00_u03b2_248_, lean_object* v_f_249_, lean_object* v_init_250_, lean_object* v_l_251_){
_start:
{
lean_object* v___x_252_; 
v___x_252_ = l_List_foldrTR___redArg(v_f_249_, v_init_250_, v_l_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR___redArg___lam__0(lean_object* v_inst_253_, lean_object* v_x1_254_, lean_object* v_x2_255_){
_start:
{
lean_object* v___x_256_; 
v___x_256_ = lean_apply_2(v_inst_253_, v_x1_254_, v_x2_255_);
return v___x_256_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR___redArg(lean_object* v_inst_257_, lean_object* v_inst_258_, lean_object* v_l_259_){
_start:
{
lean_object* v___f_260_; lean_object* v___x_261_; 
v___f_260_ = lean_alloc_closure((void*)(l_List_sumTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_260_, 0, v_inst_257_);
v___x_261_ = l_List_foldrTR___redArg(v___f_260_, v_inst_258_, v_l_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_List_sumTR(lean_object* v_00_u03b1_262_, lean_object* v_inst_263_, lean_object* v_inst_264_, lean_object* v_l_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_List_sumTR___redArg(v_inst_263_, v_inst_264_, v_l_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_List_prodTR___redArg(lean_object* v_inst_267_, lean_object* v_inst_268_, lean_object* v_l_269_){
_start:
{
lean_object* v___f_270_; lean_object* v___x_271_; 
v___f_270_ = lean_alloc_closure((void*)(l_List_sumTR___redArg___lam__0), 3, 1);
lean_closure_set(v___f_270_, 0, v_inst_267_);
v___x_271_ = l_List_foldrTR___redArg(v___f_270_, v_inst_268_, v_l_269_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_List_prodTR(lean_object* v_00_u03b1_272_, lean_object* v_inst_273_, lean_object* v_inst_274_, lean_object* v_l_275_){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = l_List_prodTR___redArg(v_inst_273_, v_inst_274_, v_l_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___lam__0(lean_object* v_x_277_, lean_object* v_b_278_, lean_object* v_c_279_, lean_object* v_a_280_, lean_object* v_m_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = lean_apply_4(v_x_277_, v_b_278_, v_c_279_, v_a_280_, lean_box(0));
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(lean_object* v_x_283_, lean_object* v_as_284_, size_t v_i_285_, size_t v_stop_286_, lean_object* v_b_287_){
_start:
{
uint8_t v___x_288_; 
v___x_288_ = lean_usize_dec_eq(v_i_285_, v_stop_286_);
if (v___x_288_ == 0)
{
size_t v___x_289_; size_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_sub(v_i_285_, v___x_289_);
v___x_291_ = lean_array_uget_borrowed(v_as_284_, v___x_290_);
lean_inc(v_x_283_);
lean_inc(v___x_291_);
v___x_292_ = lean_apply_2(v_x_283_, v___x_291_, v_b_287_);
v_i_285_ = v___x_290_;
v_b_287_ = v___x_292_;
goto _start;
}
else
{
lean_dec(v_x_283_);
return v_b_287_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg___boxed(lean_object* v_x_294_, lean_object* v_as_295_, lean_object* v_i_296_, lean_object* v_stop_297_, lean_object* v_b_298_){
_start:
{
size_t v_i_boxed_299_; size_t v_stop_boxed_300_; lean_object* v_res_301_; 
v_i_boxed_299_ = lean_unbox_usize(v_i_296_);
lean_dec(v_i_296_);
v_stop_boxed_300_ = lean_unbox_usize(v_stop_297_);
lean_dec(v_stop_297_);
v_res_301_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_294_, v_as_295_, v_i_boxed_299_, v_stop_boxed_300_, v_b_298_);
lean_dec_ref(v_as_295_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(lean_object* v_x_302_, lean_object* v_init_303_, lean_object* v_l_304_){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_305_ = lean_array_mk(v_l_304_);
v___x_306_ = lean_array_get_size(v___x_305_);
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_nat_dec_lt(v___x_307_, v___x_306_);
if (v___x_308_ == 0)
{
lean_dec_ref(v___x_305_);
lean_dec(v_x_302_);
return v_init_303_;
}
else
{
size_t v___x_309_; size_t v___x_310_; lean_object* v___x_311_; 
v___x_309_ = lean_usize_of_nat(v___x_306_);
v___x_310_ = ((size_t)0ULL);
v___x_311_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_302_, v___x_305_, v___x_309_, v___x_310_, v_init_303_);
lean_dec_ref(v___x_305_);
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg(lean_object* v_x_312_, lean_object* v_x_313_, lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v_x_316_){
_start:
{
if (lean_obj_tag(v_x_312_) == 0)
{
lean_dec(v_x_316_);
lean_dec(v_x_314_);
lean_dec(v_x_313_);
lean_inc(v_x_315_);
return v_x_315_;
}
else
{
lean_object* v_head_317_; lean_object* v_tail_318_; lean_object* v___f_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v_head_317_ = lean_ctor_get(v_x_312_, 0);
lean_inc(v_head_317_);
v_tail_318_ = lean_ctor_get(v_x_312_, 1);
lean_inc_n(v_tail_318_, 2);
lean_dec_ref_known(v_x_312_, 2);
lean_inc(v_x_316_);
v___f_319_ = lean_alloc_closure((void*)(l_List_foldrRecOnImpl___redArg___lam__0), 5, 1);
lean_closure_set(v___f_319_, 0, v_x_316_);
lean_inc(v_x_314_);
lean_inc(v_x_313_);
v___x_320_ = l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(v_x_313_, v_x_314_, v_tail_318_);
v___x_321_ = l_List_foldrRecOnImpl___redArg(v_tail_318_, v_x_313_, v_x_314_, v_x_315_, v___f_319_);
v___x_322_ = lean_apply_4(v_x_316_, v___x_320_, v___x_321_, v_head_317_, lean_box(0));
return v___x_322_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___redArg___boxed(lean_object* v_x_323_, lean_object* v_x_324_, lean_object* v_x_325_, lean_object* v_x_326_, lean_object* v_x_327_){
_start:
{
lean_object* v_res_328_; 
v_res_328_ = l_List_foldrRecOnImpl___redArg(v_x_323_, v_x_324_, v_x_325_, v_x_326_, v_x_327_);
lean_dec(v_x_326_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl(lean_object* v_00_u03b2_329_, lean_object* v_00_u03b1_330_, lean_object* v_motive_331_, lean_object* v_x_332_, lean_object* v_x_333_, lean_object* v_x_334_, lean_object* v_x_335_, lean_object* v_x_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_List_foldrRecOnImpl___redArg(v_x_332_, v_x_333_, v_x_334_, v_x_335_, v_x_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_List_foldrRecOnImpl___boxed(lean_object* v_00_u03b2_338_, lean_object* v_00_u03b1_339_, lean_object* v_motive_340_, lean_object* v_x_341_, lean_object* v_x_342_, lean_object* v_x_343_, lean_object* v_x_344_, lean_object* v_x_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_List_foldrRecOnImpl(v_00_u03b2_338_, v_00_u03b1_339_, v_motive_340_, v_x_341_, v_x_342_, v_x_343_, v_x_344_, v_x_345_);
lean_dec(v_x_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0(lean_object* v_00_u03b1_347_, lean_object* v_00_u03b2_348_, lean_object* v_x_349_, lean_object* v_init_350_, lean_object* v_l_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_List_foldrTR___at___00List_foldrRecOnImpl_spec__0___redArg(v_x_349_, v_init_350_, v_l_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0(lean_object* v_00_u03b1_353_, lean_object* v_00_u03b2_354_, lean_object* v_x_355_, lean_object* v_as_356_, size_t v_i_357_, size_t v_stop_358_, lean_object* v_b_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___redArg(v_x_355_, v_as_356_, v_i_357_, v_stop_358_, v_b_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0___boxed(lean_object* v_00_u03b1_361_, lean_object* v_00_u03b2_362_, lean_object* v_x_363_, lean_object* v_as_364_, lean_object* v_i_365_, lean_object* v_stop_366_, lean_object* v_b_367_){
_start:
{
size_t v_i_boxed_368_; size_t v_stop_boxed_369_; lean_object* v_res_370_; 
v_i_boxed_368_ = lean_unbox_usize(v_i_365_);
lean_dec(v_i_365_);
v_stop_boxed_369_ = lean_unbox_usize(v_stop_366_);
lean_dec(v_stop_366_);
v_res_370_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_foldrRecOnImpl_spec__0_spec__0(v_00_u03b1_361_, v_00_u03b2_362_, v_x_363_, v_as_364_, v_i_boxed_368_, v_stop_boxed_369_, v_b_367_);
lean_dec_ref(v_as_364_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_foldrRecOnImpl_match__1_splitter___redArg(lean_object* v_x_371_, lean_object* v_x_372_, lean_object* v_x_373_, lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_h__1_376_, lean_object* v_h__2_377_){
_start:
{
if (lean_obj_tag(v_x_371_) == 0)
{
lean_object* v___x_378_; 
lean_dec(v_h__2_377_);
v___x_378_ = lean_apply_4(v_h__1_376_, v_x_372_, v_x_373_, v_x_374_, v_x_375_);
return v___x_378_;
}
else
{
lean_object* v_head_379_; lean_object* v_tail_380_; lean_object* v___x_381_; 
lean_dec(v_h__1_376_);
v_head_379_ = lean_ctor_get(v_x_371_, 0);
lean_inc(v_head_379_);
v_tail_380_ = lean_ctor_get(v_x_371_, 1);
lean_inc(v_tail_380_);
lean_dec_ref_known(v_x_371_, 2);
v___x_381_ = lean_apply_6(v_h__2_377_, v_head_379_, v_tail_380_, v_x_372_, v_x_373_, v_x_374_, v_x_375_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_foldrRecOnImpl_match__1_splitter(lean_object* v_00_u03b2_382_, lean_object* v_00_u03b1_383_, lean_object* v_motive_384_, lean_object* v_motive_385_, lean_object* v_x_386_, lean_object* v_x_387_, lean_object* v_x_388_, lean_object* v_x_389_, lean_object* v_x_390_, lean_object* v_h__1_391_, lean_object* v_h__2_392_){
_start:
{
if (lean_obj_tag(v_x_386_) == 0)
{
lean_object* v___x_393_; 
lean_dec(v_h__2_392_);
v___x_393_ = lean_apply_4(v_h__1_391_, v_x_387_, v_x_388_, v_x_389_, v_x_390_);
return v___x_393_;
}
else
{
lean_object* v_head_394_; lean_object* v_tail_395_; lean_object* v___x_396_; 
lean_dec(v_h__1_391_);
v_head_394_ = lean_ctor_get(v_x_386_, 0);
lean_inc(v_head_394_);
v_tail_395_ = lean_ctor_get(v_x_386_, 1);
lean_inc(v_tail_395_);
lean_dec_ref_known(v_x_386_, 2);
v___x_396_ = lean_apply_6(v_h__2_392_, v_head_394_, v_tail_395_, v_x_387_, v_x_388_, v_x_389_, v_x_390_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(lean_object* v_f_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
if (lean_obj_tag(v_a_398_) == 0)
{
lean_object* v___x_400_; 
lean_dec_ref(v_f_397_);
v___x_400_ = lean_array_to_list(v_a_399_);
return v___x_400_;
}
else
{
lean_object* v_head_401_; lean_object* v_tail_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_head_401_ = lean_ctor_get(v_a_398_, 0);
lean_inc(v_head_401_);
v_tail_402_ = lean_ctor_get(v_a_398_, 1);
lean_inc(v_tail_402_);
lean_dec_ref_known(v_a_398_, 2);
lean_inc_ref(v_f_397_);
v___x_403_ = lean_apply_1(v_f_397_, v_head_401_);
v___x_404_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_399_, v___x_403_);
v_a_398_ = v_tail_402_;
v_a_399_ = v___x_404_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_object* v_00_u03b1_406_, lean_object* v_00_u03b2_407_, lean_object* v_f_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_408_, v_a_409_, v_a_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_List_flatMapTR___redArg(lean_object* v_f_412_, lean_object* v_as_413_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_415_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_412_, v_as_413_, v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_List_flatMapTR(lean_object* v_00_u03b1_416_, lean_object* v_00_u03b2_417_, lean_object* v_f_418_, lean_object* v_as_419_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_421_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v_f_418_, v_as_419_, v___x_420_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_List_flattenTR___redArg(lean_object* v_l_423_){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_424_ = ((lean_object*)(l_List_flattenTR___redArg___closed__0));
v___x_425_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_426_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v___x_424_, v_l_423_, v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_List_flattenTR(lean_object* v_00_u03b1_427_, lean_object* v_l_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = ((lean_object*)(l_List_flattenTR___redArg___closed__0));
v___x_430_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_431_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___redArg(v___x_429_, v_l_428_, v___x_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object* v_l_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
if (lean_obj_tag(v_a_433_) == 0)
{
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_inc(v_l_432_);
return v_l_432_;
}
else
{
lean_object* v_head_436_; lean_object* v_tail_437_; lean_object* v_zero_438_; uint8_t v_isZero_439_; 
v_head_436_ = lean_ctor_get(v_a_433_, 0);
lean_inc(v_head_436_);
v_tail_437_ = lean_ctor_get(v_a_433_, 1);
lean_inc(v_tail_437_);
lean_dec_ref_known(v_a_433_, 2);
v_zero_438_ = lean_unsigned_to_nat(0u);
v_isZero_439_ = lean_nat_dec_eq(v_a_434_, v_zero_438_);
if (v_isZero_439_ == 1)
{
lean_object* v___x_440_; 
lean_dec(v_tail_437_);
lean_dec(v_head_436_);
lean_dec(v_a_434_);
v___x_440_ = lean_array_to_list(v_a_435_);
return v___x_440_;
}
else
{
lean_object* v_one_441_; lean_object* v_n_442_; lean_object* v___x_443_; 
v_one_441_ = lean_unsigned_to_nat(1u);
v_n_442_ = lean_nat_sub(v_a_434_, v_one_441_);
lean_dec(v_a_434_);
v___x_443_ = lean_array_push(v_a_435_, v_head_436_);
v_a_433_ = v_tail_437_;
v_a_434_ = v_n_442_;
v_a_435_ = v___x_443_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg___boxed(lean_object* v_l_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_445_, v_a_446_, v_a_447_, v_a_448_);
lean_dec(v_l_445_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object* v_00_u03b1_450_, lean_object* v_l_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_451_, v_a_452_, v_a_453_, v_a_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___boxed(lean_object* v_00_u03b1_456_, lean_object* v_l_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(v_00_u03b1_456_, v_l_457_, v_a_458_, v_a_459_, v_a_460_);
lean_dec(v_l_457_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_List_takeTR___redArg(lean_object* v_n_462_, lean_object* v_l_463_){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_463_);
v___x_465_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_463_, v_l_463_, v_n_462_, v___x_464_);
lean_dec(v_l_463_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_List_takeTR(lean_object* v_00_u03b1_466_, lean_object* v_n_467_, lean_object* v_l_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_468_);
v___x_470_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_l_468_, v_l_468_, v_n_467_, v___x_469_);
lean_dec(v_l_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___redArg(lean_object* v_x_471_, lean_object* v_x_472_, lean_object* v_h__1_473_, lean_object* v_h__2_474_, lean_object* v_h__3_475_){
_start:
{
lean_object* v_zero_476_; uint8_t v_isZero_477_; 
v_zero_476_ = lean_unsigned_to_nat(0u);
v_isZero_477_ = lean_nat_dec_eq(v_x_471_, v_zero_476_);
if (v_isZero_477_ == 1)
{
lean_object* v___x_478_; 
lean_dec(v_h__3_475_);
lean_dec(v_h__2_474_);
v___x_478_ = lean_apply_1(v_h__1_473_, v_x_472_);
return v___x_478_;
}
else
{
lean_object* v_one_479_; lean_object* v_n_480_; 
lean_dec(v_h__1_473_);
v_one_479_ = lean_unsigned_to_nat(1u);
v_n_480_ = lean_nat_sub(v_x_471_, v_one_479_);
if (lean_obj_tag(v_x_472_) == 0)
{
lean_object* v___x_481_; 
lean_dec(v_h__3_475_);
v___x_481_ = lean_apply_1(v_h__2_474_, v_n_480_);
return v___x_481_;
}
else
{
lean_object* v_head_482_; lean_object* v_tail_483_; lean_object* v___x_484_; 
lean_dec(v_h__2_474_);
v_head_482_ = lean_ctor_get(v_x_472_, 0);
lean_inc(v_head_482_);
v_tail_483_ = lean_ctor_get(v_x_472_, 1);
lean_inc(v_tail_483_);
lean_dec_ref_known(v_x_472_, 2);
v___x_484_ = lean_apply_3(v_h__3_475_, v_n_480_, v_head_482_, v_tail_483_);
return v___x_484_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___redArg___boxed(lean_object* v_x_485_, lean_object* v_x_486_, lean_object* v_h__1_487_, lean_object* v_h__2_488_, lean_object* v_h__3_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___redArg(v_x_485_, v_x_486_, v_h__1_487_, v_h__2_488_, v_h__3_489_);
lean_dec(v_x_485_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter(lean_object* v_00_u03b1_491_, lean_object* v_motive_492_, lean_object* v_x_493_, lean_object* v_x_494_, lean_object* v_h__1_495_, lean_object* v_h__2_496_, lean_object* v_h__3_497_){
_start:
{
lean_object* v_zero_498_; uint8_t v_isZero_499_; 
v_zero_498_ = lean_unsigned_to_nat(0u);
v_isZero_499_ = lean_nat_dec_eq(v_x_493_, v_zero_498_);
if (v_isZero_499_ == 1)
{
lean_object* v___x_500_; 
lean_dec(v_h__3_497_);
lean_dec(v_h__2_496_);
v___x_500_ = lean_apply_1(v_h__1_495_, v_x_494_);
return v___x_500_;
}
else
{
lean_object* v_one_501_; lean_object* v_n_502_; 
lean_dec(v_h__1_495_);
v_one_501_ = lean_unsigned_to_nat(1u);
v_n_502_ = lean_nat_sub(v_x_493_, v_one_501_);
if (lean_obj_tag(v_x_494_) == 0)
{
lean_object* v___x_503_; 
lean_dec(v_h__3_497_);
v___x_503_ = lean_apply_1(v_h__2_496_, v_n_502_);
return v___x_503_;
}
else
{
lean_object* v_head_504_; lean_object* v_tail_505_; lean_object* v___x_506_; 
lean_dec(v_h__2_496_);
v_head_504_ = lean_ctor_get(v_x_494_, 0);
lean_inc(v_head_504_);
v_tail_505_ = lean_ctor_get(v_x_494_, 1);
lean_inc(v_tail_505_);
lean_dec_ref_known(v_x_494_, 2);
v___x_506_ = lean_apply_3(v_h__3_497_, v_n_502_, v_head_504_, v_tail_505_);
return v___x_506_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_take_match__1_splitter___boxed(lean_object* v_00_u03b1_507_, lean_object* v_motive_508_, lean_object* v_x_509_, lean_object* v_x_510_, lean_object* v_h__1_511_, lean_object* v_h__2_512_, lean_object* v_h__3_513_){
_start:
{
lean_object* v_res_514_; 
v_res_514_ = l___private_Init_Data_List_Impl_0__List_take_match__1_splitter(v_00_u03b1_507_, v_motive_508_, v_x_509_, v_x_510_, v_h__1_511_, v_h__2_512_, v_h__3_513_);
lean_dec(v_x_509_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___redArg(lean_object* v_l_515_, lean_object* v_start_516_, lean_object* v_stop_517_){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_518_ = lean_nat_sub(v_stop_517_, v_start_516_);
v___x_519_ = l_List_drop___redArg(v_start_516_, v_l_515_);
v___x_520_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v___x_519_);
v___x_521_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_519_, v___x_519_, v___x_518_, v___x_520_);
lean_dec(v___x_519_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___redArg___boxed(lean_object* v_l_522_, lean_object* v_start_523_, lean_object* v_stop_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_List_extractTR___redArg(v_l_522_, v_start_523_, v_stop_524_);
lean_dec(v_stop_524_);
lean_dec(v_l_522_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR(lean_object* v_00_u03b1_526_, lean_object* v_l_527_, lean_object* v_start_528_, lean_object* v_stop_529_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_530_ = lean_nat_sub(v_stop_529_, v_start_528_);
v___x_531_ = l_List_drop___redArg(v_start_528_, v_l_527_);
v___x_532_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v___x_531_);
v___x_533_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_531_, v___x_531_, v___x_530_, v___x_532_);
lean_dec(v___x_531_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_List_extractTR___boxed(lean_object* v_00_u03b1_534_, lean_object* v_l_535_, lean_object* v_start_536_, lean_object* v_stop_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_List_extractTR(v_00_u03b1_534_, v_l_535_, v_start_536_, v_stop_537_);
lean_dec(v_stop_537_);
lean_dec(v_l_535_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg(lean_object* v_xs_539_, lean_object* v_i_540_){
_start:
{
lean_object* v_len_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v_len_541_ = l_List_lengthTR___redArg(v_xs_539_);
v___x_542_ = lean_unsigned_to_nat(1u);
v___x_543_ = lean_nat_dec_le(v_len_541_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v_i_544_; lean_object* v___x_545_; lean_object* v_ys_546_; lean_object* v_zs_547_; lean_object* v___x_548_; 
v_i_544_ = lean_nat_mod(v_i_540_, v_len_541_);
lean_dec(v_len_541_);
v___x_545_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_i_544_);
lean_inc(v_xs_539_);
v_ys_546_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_xs_539_, v_xs_539_, v_i_544_, v___x_545_);
v_zs_547_ = l_List_drop___redArg(v_i_544_, v_xs_539_);
lean_dec(v_xs_539_);
v___x_548_ = l_List_appendTR___redArg(v_zs_547_, v_ys_546_);
return v___x_548_;
}
else
{
lean_dec(v_len_541_);
return v_xs_539_;
}
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___redArg___boxed(lean_object* v_xs_549_, lean_object* v_i_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_List_rotateLeftTR___redArg(v_xs_549_, v_i_550_);
lean_dec(v_i_550_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR(lean_object* v_00_u03b1_552_, lean_object* v_xs_553_, lean_object* v_i_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_List_rotateLeftTR___redArg(v_xs_553_, v_i_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_List_rotateLeftTR___boxed(lean_object* v_00_u03b1_556_, lean_object* v_xs_557_, lean_object* v_i_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_List_rotateLeftTR(v_00_u03b1_556_, v_xs_557_, v_i_558_);
lean_dec(v_i_558_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg(lean_object* v_xs_560_, lean_object* v_i_561_){
_start:
{
lean_object* v_len_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v_len_562_ = l_List_lengthTR___redArg(v_xs_560_);
v___x_563_ = lean_unsigned_to_nat(1u);
v___x_564_ = lean_nat_dec_le(v_len_562_, v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v_i_566_; lean_object* v___x_567_; lean_object* v_ys_568_; lean_object* v_zs_569_; lean_object* v___x_570_; 
v___x_565_ = lean_nat_mod(v_i_561_, v_len_562_);
v_i_566_ = lean_nat_sub(v_len_562_, v___x_565_);
lean_dec(v___x_565_);
lean_dec(v_len_562_);
v___x_567_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_i_566_);
lean_inc(v_xs_560_);
v_ys_568_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_xs_560_, v_xs_560_, v_i_566_, v___x_567_);
v_zs_569_ = l_List_drop___redArg(v_i_566_, v_xs_560_);
lean_dec(v_xs_560_);
v___x_570_ = l_List_appendTR___redArg(v_zs_569_, v_ys_568_);
return v___x_570_;
}
else
{
lean_dec(v_len_562_);
return v_xs_560_;
}
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___redArg___boxed(lean_object* v_xs_571_, lean_object* v_i_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_List_rotateRightTR___redArg(v_xs_571_, v_i_572_);
lean_dec(v_i_572_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR(lean_object* v_00_u03b1_574_, lean_object* v_xs_575_, lean_object* v_i_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_List_rotateRightTR___redArg(v_xs_575_, v_i_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_List_rotateRightTR___boxed(lean_object* v_00_u03b1_578_, lean_object* v_xs_579_, lean_object* v_i_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_List_rotateRightTR(v_00_u03b1_578_, v_xs_579_, v_i_580_);
lean_dec(v_i_580_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(lean_object* v_p_582_, lean_object* v_l_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
if (lean_obj_tag(v_a_584_) == 0)
{
lean_dec_ref(v_a_585_);
lean_dec_ref(v_p_582_);
lean_inc(v_l_583_);
return v_l_583_;
}
else
{
lean_object* v_head_586_; lean_object* v_tail_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v_head_586_ = lean_ctor_get(v_a_584_, 0);
lean_inc_n(v_head_586_, 2);
v_tail_587_ = lean_ctor_get(v_a_584_, 1);
lean_inc(v_tail_587_);
lean_dec_ref_known(v_a_584_, 2);
lean_inc_ref(v_p_582_);
v___x_588_ = lean_apply_1(v_p_582_, v_head_586_);
v___x_589_ = lean_unbox(v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; 
lean_dec(v_tail_587_);
lean_dec(v_head_586_);
lean_dec_ref(v_p_582_);
v___x_590_ = lean_array_to_list(v_a_585_);
return v___x_590_;
}
else
{
lean_object* v___x_591_; 
v___x_591_ = lean_array_push(v_a_585_, v_head_586_);
v_a_584_ = v_tail_587_;
v_a_585_ = v___x_591_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg___boxed(lean_object* v_p_593_, lean_object* v_l_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_593_, v_l_594_, v_a_595_, v_a_596_);
lean_dec(v_l_594_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go(lean_object* v_00_u03b1_598_, lean_object* v_p_599_, lean_object* v_l_600_, lean_object* v_a_601_, lean_object* v_a_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_599_, v_l_600_, v_a_601_, v_a_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___boxed(lean_object* v_00_u03b1_604_, lean_object* v_p_605_, lean_object* v_l_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go(v_00_u03b1_604_, v_p_605_, v_l_606_, v_a_607_, v_a_608_);
lean_dec(v_l_606_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_List_takeWhileTR___redArg(lean_object* v_p_610_, lean_object* v_l_611_){
_start:
{
lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_612_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_611_);
v___x_613_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_610_, v_l_611_, v_l_611_, v___x_612_);
lean_dec(v_l_611_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_List_takeWhileTR(lean_object* v_00_u03b1_614_, lean_object* v_p_615_, lean_object* v_l_616_){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_616_);
v___x_618_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___redArg(v_p_615_, v_l_616_, v_l_616_, v___x_617_);
lean_dec(v_l_616_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go_match__1_splitter___redArg(lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_h__1_621_, lean_object* v_h__2_622_){
_start:
{
if (lean_obj_tag(v_x_619_) == 0)
{
lean_object* v___x_623_; 
lean_dec(v_h__2_622_);
v___x_623_ = lean_apply_1(v_h__1_621_, v_x_620_);
return v___x_623_;
}
else
{
lean_object* v_head_624_; lean_object* v_tail_625_; lean_object* v___x_626_; 
lean_dec(v_h__1_621_);
v_head_624_ = lean_ctor_get(v_x_619_, 0);
lean_inc(v_head_624_);
v_tail_625_ = lean_ctor_get(v_x_619_, 1);
lean_inc(v_tail_625_);
lean_dec_ref_known(v_x_619_, 2);
v___x_626_ = lean_apply_3(v_h__2_622_, v_head_624_, v_tail_625_, v_x_620_);
return v___x_626_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go_match__1_splitter(lean_object* v_00_u03b1_627_, lean_object* v_motive_628_, lean_object* v_x_629_, lean_object* v_x_630_, lean_object* v_h__1_631_, lean_object* v_h__2_632_){
_start:
{
if (lean_obj_tag(v_x_629_) == 0)
{
lean_object* v___x_633_; 
lean_dec(v_h__2_632_);
v___x_633_ = lean_apply_1(v_h__1_631_, v_x_630_);
return v___x_633_;
}
else
{
lean_object* v_head_634_; lean_object* v_tail_635_; lean_object* v___x_636_; 
lean_dec(v_h__1_631_);
v_head_634_ = lean_ctor_get(v_x_629_, 0);
lean_inc(v_head_634_);
v_tail_635_ = lean_ctor_get(v_x_629_, 1);
lean_inc(v_tail_635_);
lean_dec_ref_known(v_x_629_, 2);
v___x_636_ = lean_apply_3(v_h__2_632_, v_head_634_, v_tail_635_, v_x_630_);
return v___x_636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___redArg(uint8_t v_x_637_, lean_object* v_h__1_638_, lean_object* v_h__2_639_){
_start:
{
if (v_x_637_ == 0)
{
lean_object* v___x_640_; lean_object* v___x_641_; 
lean_dec(v_h__1_638_);
v___x_640_ = lean_box(0);
v___x_641_ = lean_apply_1(v_h__2_639_, v___x_640_);
return v___x_641_;
}
else
{
lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v_h__2_639_);
v___x_642_ = lean_box(0);
v___x_643_ = lean_apply_1(v_h__1_638_, v___x_642_);
return v___x_643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___redArg___boxed(lean_object* v_x_644_, lean_object* v_h__1_645_, lean_object* v_h__2_646_){
_start:
{
uint8_t v_x_24__boxed_647_; lean_object* v_res_648_; 
v_x_24__boxed_647_ = lean_unbox(v_x_644_);
v_res_648_ = l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___redArg(v_x_24__boxed_647_, v_h__1_645_, v_h__2_646_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter(lean_object* v_motive_649_, uint8_t v_x_650_, lean_object* v_h__1_651_, lean_object* v_h__2_652_){
_start:
{
if (v_x_650_ == 0)
{
lean_object* v___x_653_; lean_object* v___x_654_; 
lean_dec(v_h__1_651_);
v___x_653_ = lean_box(0);
v___x_654_ = lean_apply_1(v_h__2_652_, v___x_653_);
return v___x_654_;
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; 
lean_dec(v_h__2_652_);
v___x_655_ = lean_box(0);
v___x_656_ = lean_apply_1(v_h__1_651_, v___x_655_);
return v___x_656_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter___boxed(lean_object* v_motive_657_, lean_object* v_x_658_, lean_object* v_h__1_659_, lean_object* v_h__2_660_){
_start:
{
uint8_t v_x_35__boxed_661_; lean_object* v_res_662_; 
v_x_35__boxed_661_ = lean_unbox(v_x_658_);
v_res_662_ = l___private_Init_Data_List_Impl_0__List_filter_match__1_splitter(v_motive_657_, v_x_35__boxed_661_, v_h__1_659_, v_h__2_660_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_List_dropLastTR___redArg(lean_object* v_l_663_){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_664_ = lean_array_mk(v_l_663_);
v___x_665_ = lean_array_pop(v___x_664_);
v___x_666_ = lean_array_to_list(v___x_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_List_dropLastTR(lean_object* v_00_u03b1_667_, lean_object* v_l_668_){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_669_ = lean_array_mk(v_l_668_);
v___x_670_ = lean_array_pop(v___x_669_);
v___x_671_ = lean_array_to_list(v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(lean_object* v_p_672_, lean_object* v_x_673_){
_start:
{
if (lean_obj_tag(v_x_673_) == 0)
{
lean_object* v___x_674_; 
lean_dec_ref(v_p_672_);
v___x_674_ = lean_box(0);
return v___x_674_;
}
else
{
lean_object* v_head_675_; lean_object* v_tail_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_head_675_ = lean_ctor_get(v_x_673_, 0);
lean_inc_n(v_head_675_, 2);
v_tail_676_ = lean_ctor_get(v_x_673_, 1);
lean_inc(v_tail_676_);
lean_dec_ref_known(v_x_673_, 2);
lean_inc_ref(v_p_672_);
v___x_677_ = lean_apply_1(v_p_672_, v_head_675_);
v___x_678_ = lean_unbox(v___x_677_);
if (v___x_678_ == 0)
{
lean_dec(v_head_675_);
v_x_673_ = v_tail_676_;
goto _start;
}
else
{
lean_object* v___x_680_; 
lean_dec(v_tail_676_);
lean_dec_ref(v_p_672_);
v___x_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_680_, 0, v_head_675_);
return v___x_680_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findRev_x3fTR___redArg(lean_object* v_p_681_, lean_object* v_l_682_){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = l_List_reverse___redArg(v_l_682_);
v___x_684_ = l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(v_p_681_, v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_List_findRev_x3fTR(lean_object* v_00_u03b1_685_, lean_object* v_p_686_, lean_object* v_l_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_List_findRev_x3fTR___redArg(v_p_686_, v_l_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00List_findRev_x3fTR_spec__0(lean_object* v_00_u03b1_689_, lean_object* v_p_690_, lean_object* v_x_691_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = l_List_find_x3f___at___00List_findRev_x3fTR_spec__0___redArg(v_p_690_, v_x_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findSome_x3f_match__1_splitter___redArg(lean_object* v_x_693_, lean_object* v_h__1_694_, lean_object* v_h__2_695_){
_start:
{
if (lean_obj_tag(v_x_693_) == 0)
{
lean_object* v___x_696_; lean_object* v___x_697_; 
lean_dec(v_h__1_694_);
v___x_696_ = lean_box(0);
v___x_697_ = lean_apply_1(v_h__2_695_, v___x_696_);
return v___x_697_;
}
else
{
lean_object* v_val_698_; lean_object* v___x_699_; 
lean_dec(v_h__2_695_);
v_val_698_ = lean_ctor_get(v_x_693_, 0);
lean_inc(v_val_698_);
lean_dec_ref_known(v_x_693_, 1);
v___x_699_ = lean_apply_1(v_h__1_694_, v_val_698_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findSome_x3f_match__1_splitter(lean_object* v_00_u03b2_700_, lean_object* v_motive_701_, lean_object* v_x_702_, lean_object* v_h__1_703_, lean_object* v_h__2_704_){
_start:
{
if (lean_obj_tag(v_x_702_) == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; 
lean_dec(v_h__1_703_);
v___x_705_ = lean_box(0);
v___x_706_ = lean_apply_1(v_h__2_704_, v___x_705_);
return v___x_706_;
}
else
{
lean_object* v_val_707_; lean_object* v___x_708_; 
lean_dec(v_h__2_704_);
v_val_707_ = lean_ctor_get(v_x_702_, 0);
lean_inc(v_val_707_);
lean_dec_ref_known(v_x_702_, 1);
v___x_708_ = lean_apply_1(v_h__1_703_, v_val_707_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(lean_object* v_f_709_, lean_object* v_x_710_){
_start:
{
if (lean_obj_tag(v_x_710_) == 0)
{
lean_object* v___x_711_; 
lean_dec_ref(v_f_709_);
v___x_711_ = lean_box(0);
return v___x_711_;
}
else
{
lean_object* v_head_712_; lean_object* v_tail_713_; lean_object* v___x_714_; 
v_head_712_ = lean_ctor_get(v_x_710_, 0);
lean_inc(v_head_712_);
v_tail_713_ = lean_ctor_get(v_x_710_, 1);
lean_inc(v_tail_713_);
lean_dec_ref_known(v_x_710_, 2);
lean_inc_ref(v_f_709_);
v___x_714_ = lean_apply_1(v_f_709_, v_head_712_);
if (lean_obj_tag(v___x_714_) == 0)
{
v_x_710_ = v_tail_713_;
goto _start;
}
else
{
lean_dec(v_tail_713_);
lean_dec_ref(v_f_709_);
return v___x_714_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR___redArg(lean_object* v_f_716_, lean_object* v_l_717_){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = l_List_reverse___redArg(v_l_717_);
v___x_719_ = l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(v_f_716_, v___x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_List_findSomeRev_x3fTR(lean_object* v_00_u03b1_720_, lean_object* v_00_u03b2_721_, lean_object* v_f_722_, lean_object* v_l_723_){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = l_List_findSomeRev_x3fTR___redArg(v_f_722_, v_l_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0(lean_object* v_00_u03b1_725_, lean_object* v_00_u03b2_726_, lean_object* v_f_727_, lean_object* v_x_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_List_findSome_x3f___at___00List_findSomeRev_x3fTR_spec__0___redArg(v_f_727_, v_x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___lam__0(lean_object* v_x1_730_, lean_object* v_x2_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_732_, 0, v_x1_730_);
lean_ctor_set(v___x_732_, 1, v_x2_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(lean_object* v_inst_734_, lean_object* v_l_735_, lean_object* v_b_736_, lean_object* v_c_737_, lean_object* v_a_738_, lean_object* v_a_739_){
_start:
{
if (lean_obj_tag(v_a_738_) == 0)
{
lean_dec_ref(v_a_739_);
lean_dec(v_c_737_);
lean_dec(v_b_736_);
lean_dec_ref(v_inst_734_);
lean_inc(v_l_735_);
return v_l_735_;
}
else
{
lean_object* v_head_740_; lean_object* v_tail_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_760_; 
v_head_740_ = lean_ctor_get(v_a_738_, 0);
v_tail_741_ = lean_ctor_get(v_a_738_, 1);
v_isSharedCheck_760_ = !lean_is_exclusive(v_a_738_);
if (v_isSharedCheck_760_ == 0)
{
v___x_743_ = v_a_738_;
v_isShared_744_ = v_isSharedCheck_760_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_tail_741_);
lean_inc(v_head_740_);
lean_dec(v_a_738_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_760_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
lean_inc_ref(v_inst_734_);
lean_inc(v_head_740_);
lean_inc(v_b_736_);
v___x_745_ = lean_apply_2(v_inst_734_, v_b_736_, v_head_740_);
v___x_746_ = lean_unbox(v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; 
lean_del_object(v___x_743_);
v___x_747_ = lean_array_push(v_a_739_, v_head_740_);
v_a_738_ = v_tail_741_;
v_a_739_ = v___x_747_;
goto _start;
}
else
{
lean_object* v___x_750_; 
lean_dec(v_head_740_);
lean_dec(v_b_736_);
lean_dec_ref(v_inst_734_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v_c_737_);
v___x_750_ = v___x_743_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_c_737_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_tail_741_);
v___x_750_ = v_reuseFailAlloc_759_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_751_ = lean_array_get_size(v_a_739_);
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_754_ = lean_nat_dec_lt(v___x_752_, v___x_751_);
if (v___x_754_ == 0)
{
lean_dec_ref(v_a_739_);
return v___x_750_;
}
else
{
lean_object* v___f_755_; size_t v___x_756_; size_t v___x_757_; lean_object* v___x_758_; 
v___f_755_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_756_ = lean_usize_of_nat(v___x_751_);
v___x_757_ = ((size_t)0ULL);
v___x_758_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_753_, v___f_755_, v_a_739_, v___x_756_, v___x_757_, v___x_750_);
return v___x_758_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___boxed(lean_object* v_inst_761_, lean_object* v_l_762_, lean_object* v_b_763_, lean_object* v_c_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_761_, v_l_762_, v_b_763_, v_c_764_, v_a_765_, v_a_766_);
lean_dec(v_l_762_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go(lean_object* v_00_u03b1_768_, lean_object* v_inst_769_, lean_object* v_l_770_, lean_object* v_b_771_, lean_object* v_c_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_769_, v_l_770_, v_b_771_, v_c_772_, v_a_773_, v_a_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replaceTR_go___boxed(lean_object* v_00_u03b1_776_, lean_object* v_inst_777_, lean_object* v_l_778_, lean_object* v_b_779_, lean_object* v_c_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go(v_00_u03b1_776_, v_inst_777_, v_l_778_, v_b_779_, v_c_780_, v_a_781_, v_a_782_);
lean_dec(v_l_778_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_List_replaceTR___redArg(lean_object* v_inst_784_, lean_object* v_l_785_, lean_object* v_b_786_, lean_object* v_c_787_){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_785_);
v___x_789_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_784_, v_l_785_, v_b_786_, v_c_787_, v_l_785_, v___x_788_);
lean_dec(v_l_785_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_List_replaceTR(lean_object* v_00_u03b1_790_, lean_object* v_inst_791_, lean_object* v_l_792_, lean_object* v_b_793_, lean_object* v_c_794_){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_792_);
v___x_796_ = l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg(v_inst_791_, v_l_792_, v_b_793_, v_c_794_, v_l_792_, v___x_795_);
lean_dec(v_l_792_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replace_match__1_splitter___redArg(lean_object* v_x_797_, lean_object* v_x_798_, lean_object* v_x_799_, lean_object* v_h__1_800_, lean_object* v_h__2_801_){
_start:
{
if (lean_obj_tag(v_x_797_) == 0)
{
lean_object* v___x_802_; 
lean_dec(v_h__2_801_);
v___x_802_ = lean_apply_2(v_h__1_800_, v_x_798_, v_x_799_);
return v___x_802_;
}
else
{
lean_object* v_head_803_; lean_object* v_tail_804_; lean_object* v___x_805_; 
lean_dec(v_h__1_800_);
v_head_803_ = lean_ctor_get(v_x_797_, 0);
lean_inc(v_head_803_);
v_tail_804_ = lean_ctor_get(v_x_797_, 1);
lean_inc(v_tail_804_);
lean_dec_ref_known(v_x_797_, 2);
v___x_805_ = lean_apply_4(v_h__2_801_, v_head_803_, v_tail_804_, v_x_798_, v_x_799_);
return v___x_805_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_replace_match__1_splitter(lean_object* v_00_u03b1_806_, lean_object* v_motive_807_, lean_object* v_x_808_, lean_object* v_x_809_, lean_object* v_x_810_, lean_object* v_h__1_811_, lean_object* v_h__2_812_){
_start:
{
if (lean_obj_tag(v_x_808_) == 0)
{
lean_object* v___x_813_; 
lean_dec(v_h__2_812_);
v___x_813_ = lean_apply_2(v_h__1_811_, v_x_809_, v_x_810_);
return v___x_813_;
}
else
{
lean_object* v_head_814_; lean_object* v_tail_815_; lean_object* v___x_816_; 
lean_dec(v_h__1_811_);
v_head_814_ = lean_ctor_get(v_x_808_, 0);
lean_inc(v_head_814_);
v_tail_815_ = lean_ctor_get(v_x_808_, 1);
lean_inc(v_tail_815_);
lean_dec_ref_known(v_x_808_, 2);
v___x_816_ = lean_apply_4(v_h__2_812_, v_head_814_, v_tail_815_, v_x_809_, v_x_810_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(lean_object* v_f_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_){
_start:
{
if (lean_obj_tag(v_a_818_) == 0)
{
lean_object* v___x_821_; 
lean_dec(v_a_819_);
lean_dec(v_f_817_);
v___x_821_ = lean_array_to_list(v_a_820_);
return v___x_821_;
}
else
{
lean_object* v_head_822_; lean_object* v_tail_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_842_; 
v_head_822_ = lean_ctor_get(v_a_818_, 0);
v_tail_823_ = lean_ctor_get(v_a_818_, 1);
v_isSharedCheck_842_ = !lean_is_exclusive(v_a_818_);
if (v_isSharedCheck_842_ == 0)
{
v___x_825_ = v_a_818_;
v_isShared_826_ = v_isSharedCheck_842_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_tail_823_);
lean_inc(v_head_822_);
lean_dec(v_a_818_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_842_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v_zero_827_; uint8_t v_isZero_828_; 
v_zero_827_ = lean_unsigned_to_nat(0u);
v_isZero_828_ = lean_nat_dec_eq(v_a_819_, v_zero_827_);
if (v_isZero_828_ == 1)
{
lean_object* v___x_829_; lean_object* v___x_831_; 
lean_dec(v_a_819_);
v___x_829_ = lean_apply_1(v_f_817_, v_head_822_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 0, v___x_829_);
v___x_831_ = v___x_825_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_829_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_tail_823_);
v___x_831_ = v_reuseFailAlloc_837_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = lean_array_get_size(v_a_820_);
v___x_833_ = lean_nat_dec_lt(v_zero_827_, v___x_832_);
if (v___x_833_ == 0)
{
lean_dec_ref(v_a_820_);
return v___x_831_;
}
else
{
size_t v___x_834_; size_t v___x_835_; lean_object* v___x_836_; 
v___x_834_ = lean_usize_of_nat(v___x_832_);
v___x_835_ = ((size_t)0ULL);
v___x_836_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_820_, v___x_834_, v___x_835_, v___x_831_);
lean_dec_ref(v_a_820_);
return v___x_836_;
}
}
}
else
{
lean_object* v_one_838_; lean_object* v_n_839_; lean_object* v___x_840_; 
lean_del_object(v___x_825_);
v_one_838_ = lean_unsigned_to_nat(1u);
v_n_839_ = lean_nat_sub(v_a_819_, v_one_838_);
lean_dec(v_a_819_);
v___x_840_ = lean_array_push(v_a_820_, v_head_822_);
v_a_818_ = v_tail_823_;
v_a_819_ = v_n_839_;
v_a_820_ = v___x_840_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_modifyTR_go(lean_object* v_00_u03b1_843_, lean_object* v_f_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(v_f_844_, v_a_845_, v_a_846_, v_a_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTR___redArg(lean_object* v_l_849_, lean_object* v_i_850_, lean_object* v_f_851_){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_853_ = l___private_Init_Data_List_Impl_0__List_modifyTR_go___redArg(v_f_851_, v_l_849_, v_i_850_, v___x_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTR(lean_object* v_00_u03b1_854_, lean_object* v_l_855_, lean_object* v_i_856_, lean_object* v_f_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_List_modifyTR___redArg(v_l_855_, v_i_856_, v_f_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_zero_863_; uint8_t v_isZero_864_; 
v_zero_863_ = lean_unsigned_to_nat(0u);
v_isZero_864_ = lean_nat_dec_eq(v_a_860_, v_zero_863_);
if (v_isZero_864_ == 1)
{
lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; 
lean_dec(v_a_860_);
v___x_865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_865_, 0, v_a_859_);
lean_ctor_set(v___x_865_, 1, v_a_861_);
v___x_866_ = lean_array_get_size(v_a_862_);
v___x_867_ = lean_nat_dec_lt(v_zero_863_, v___x_866_);
if (v___x_867_ == 0)
{
lean_dec_ref(v_a_862_);
return v___x_865_;
}
else
{
size_t v___x_868_; size_t v___x_869_; lean_object* v___x_870_; 
v___x_868_ = lean_usize_of_nat(v___x_866_);
v___x_869_ = ((size_t)0ULL);
v___x_870_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_862_, v___x_868_, v___x_869_, v___x_865_);
lean_dec_ref(v_a_862_);
return v___x_870_;
}
}
else
{
if (lean_obj_tag(v_a_861_) == 0)
{
lean_object* v___x_871_; 
lean_dec(v_a_860_);
lean_dec(v_a_859_);
v___x_871_ = lean_array_to_list(v_a_862_);
return v___x_871_;
}
else
{
lean_object* v_head_872_; lean_object* v_tail_873_; lean_object* v_one_874_; lean_object* v_n_875_; lean_object* v___x_876_; 
v_head_872_ = lean_ctor_get(v_a_861_, 0);
lean_inc(v_head_872_);
v_tail_873_ = lean_ctor_get(v_a_861_, 1);
lean_inc(v_tail_873_);
lean_dec_ref_known(v_a_861_, 2);
v_one_874_ = lean_unsigned_to_nat(1u);
v_n_875_ = lean_nat_sub(v_a_860_, v_one_874_);
lean_dec(v_a_860_);
v___x_876_ = lean_array_push(v_a_862_, v_head_872_);
v_a_860_ = v_n_875_;
v_a_861_ = v_tail_873_;
v_a_862_ = v___x_876_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go(lean_object* v_00_u03b1_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_879_, v_a_880_, v_a_881_, v_a_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_List_insertIdxTR___redArg(lean_object* v_l_884_, lean_object* v_n_885_, lean_object* v_a_886_){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_887_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_888_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_886_, v_n_885_, v_l_884_, v___x_887_);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_List_insertIdxTR(lean_object* v_00_u03b1_889_, lean_object* v_l_890_, lean_object* v_n_891_, lean_object* v_a_892_){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_894_ = l___private_Init_Data_List_Impl_0__List_insertIdxTR_go___redArg(v_a_892_, v_n_891_, v_l_890_, v___x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go_match__1_splitter___redArg(lean_object* v_x_895_, lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_h__1_898_, lean_object* v_h__2_899_, lean_object* v_h__3_900_){
_start:
{
lean_object* v_zero_901_; uint8_t v_isZero_902_; 
v_zero_901_ = lean_unsigned_to_nat(0u);
v_isZero_902_ = lean_nat_dec_eq(v_x_895_, v_zero_901_);
if (v_isZero_902_ == 1)
{
lean_object* v___x_903_; 
lean_dec(v_h__3_900_);
lean_dec(v_h__2_899_);
lean_dec(v_x_895_);
v___x_903_ = lean_apply_2(v_h__1_898_, v_x_896_, v_x_897_);
return v___x_903_;
}
else
{
lean_dec(v_h__1_898_);
if (lean_obj_tag(v_x_896_) == 0)
{
lean_object* v___x_904_; 
lean_dec(v_h__3_900_);
v___x_904_ = lean_apply_3(v_h__2_899_, v_x_895_, v_x_897_, lean_box(0));
return v___x_904_;
}
else
{
lean_object* v_head_905_; lean_object* v_tail_906_; lean_object* v_one_907_; lean_object* v_n_908_; lean_object* v___x_909_; 
lean_dec(v_h__2_899_);
v_head_905_ = lean_ctor_get(v_x_896_, 0);
lean_inc(v_head_905_);
v_tail_906_ = lean_ctor_get(v_x_896_, 1);
lean_inc(v_tail_906_);
lean_dec_ref_known(v_x_896_, 2);
v_one_907_ = lean_unsigned_to_nat(1u);
v_n_908_ = lean_nat_sub(v_x_895_, v_one_907_);
lean_dec(v_x_895_);
v___x_909_ = lean_apply_4(v_h__3_900_, v_n_908_, v_head_905_, v_tail_906_, v_x_897_);
return v___x_909_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_insertIdxTR_go_match__1_splitter(lean_object* v_00_u03b1_910_, lean_object* v_motive_911_, lean_object* v_x_912_, lean_object* v_x_913_, lean_object* v_x_914_, lean_object* v_h__1_915_, lean_object* v_h__2_916_, lean_object* v_h__3_917_){
_start:
{
lean_object* v_zero_918_; uint8_t v_isZero_919_; 
v_zero_918_ = lean_unsigned_to_nat(0u);
v_isZero_919_ = lean_nat_dec_eq(v_x_912_, v_zero_918_);
if (v_isZero_919_ == 1)
{
lean_object* v___x_920_; 
lean_dec(v_h__3_917_);
lean_dec(v_h__2_916_);
lean_dec(v_x_912_);
v___x_920_ = lean_apply_2(v_h__1_915_, v_x_913_, v_x_914_);
return v___x_920_;
}
else
{
lean_dec(v_h__1_915_);
if (lean_obj_tag(v_x_913_) == 0)
{
lean_object* v___x_921_; 
lean_dec(v_h__3_917_);
v___x_921_ = lean_apply_3(v_h__2_916_, v_x_912_, v_x_914_, lean_box(0));
return v___x_921_;
}
else
{
lean_object* v_head_922_; lean_object* v_tail_923_; lean_object* v_one_924_; lean_object* v_n_925_; lean_object* v___x_926_; 
lean_dec(v_h__2_916_);
v_head_922_ = lean_ctor_get(v_x_913_, 0);
lean_inc(v_head_922_);
v_tail_923_ = lean_ctor_get(v_x_913_, 1);
lean_inc(v_tail_923_);
lean_dec_ref_known(v_x_913_, 2);
v_one_924_ = lean_unsigned_to_nat(1u);
v_n_925_ = lean_nat_sub(v_x_912_, v_one_924_);
lean_dec(v_x_912_);
v___x_926_ = lean_apply_4(v_h__3_917_, v_n_925_, v_head_922_, v_tail_923_, v_x_914_);
return v___x_926_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(lean_object* v_inst_927_, lean_object* v_l_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
if (lean_obj_tag(v_a_930_) == 0)
{
lean_dec_ref(v_a_931_);
lean_dec(v_a_929_);
lean_dec_ref(v_inst_927_);
lean_inc(v_l_928_);
return v_l_928_;
}
else
{
lean_object* v_head_932_; lean_object* v_tail_933_; lean_object* v___x_934_; uint8_t v___x_935_; 
v_head_932_ = lean_ctor_get(v_a_930_, 0);
lean_inc_n(v_head_932_, 2);
v_tail_933_ = lean_ctor_get(v_a_930_, 1);
lean_inc(v_tail_933_);
lean_dec_ref_known(v_a_930_, 2);
lean_inc_ref(v_inst_927_);
lean_inc(v_a_929_);
v___x_934_ = lean_apply_2(v_inst_927_, v_head_932_, v_a_929_);
v___x_935_ = lean_unbox(v___x_934_);
if (v___x_935_ == 0)
{
lean_object* v___x_936_; 
v___x_936_ = lean_array_push(v_a_931_, v_head_932_);
v_a_930_ = v_tail_933_;
v_a_931_ = v___x_936_;
goto _start;
}
else
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
lean_dec(v_head_932_);
lean_dec(v_a_929_);
lean_dec_ref(v_inst_927_);
v___x_938_ = lean_array_get_size(v_a_931_);
v___x_939_ = lean_unsigned_to_nat(0u);
v___x_940_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_941_ = lean_nat_dec_lt(v___x_939_, v___x_938_);
if (v___x_941_ == 0)
{
lean_dec_ref(v_a_931_);
return v_tail_933_;
}
else
{
lean_object* v___f_942_; size_t v___x_943_; size_t v___x_944_; lean_object* v___x_945_; 
v___f_942_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_943_ = lean_usize_of_nat(v___x_938_);
v___x_944_ = ((size_t)0ULL);
v___x_945_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_940_, v___f_942_, v_a_931_, v___x_943_, v___x_944_, v_tail_933_);
return v___x_945_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg___boxed(lean_object* v_inst_946_, lean_object* v_l_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_946_, v_l_947_, v_a_948_, v_a_949_, v_a_950_);
lean_dec(v_l_947_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go(lean_object* v_00_u03b1_952_, lean_object* v_inst_953_, lean_object* v_l_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_953_, v_l_954_, v_a_955_, v_a_956_, v_a_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___boxed(lean_object* v_00_u03b1_959_, lean_object* v_inst_960_, lean_object* v_l_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go(v_00_u03b1_959_, v_inst_960_, v_l_961_, v_a_962_, v_a_963_, v_a_964_);
lean_dec(v_l_961_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_List_eraseTR___redArg(lean_object* v_inst_966_, lean_object* v_l_967_, lean_object* v_a_968_){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_967_);
v___x_970_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_966_, v_l_967_, v_a_968_, v_l_967_, v___x_969_);
lean_dec(v_l_967_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_List_eraseTR(lean_object* v_00_u03b1_971_, lean_object* v_inst_972_, lean_object* v_l_973_, lean_object* v_a_974_){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_973_);
v___x_976_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_972_, v_l_973_, v_a_974_, v_l_973_, v___x_975_);
lean_dec(v_l_973_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(lean_object* v_p_977_, lean_object* v_l_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
if (lean_obj_tag(v_a_979_) == 0)
{
lean_dec_ref(v_a_980_);
lean_dec_ref(v_p_977_);
lean_inc(v_l_978_);
return v_l_978_;
}
else
{
lean_object* v_head_981_; lean_object* v_tail_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v_head_981_ = lean_ctor_get(v_a_979_, 0);
lean_inc_n(v_head_981_, 2);
v_tail_982_ = lean_ctor_get(v_a_979_, 1);
lean_inc(v_tail_982_);
lean_dec_ref_known(v_a_979_, 2);
lean_inc_ref(v_p_977_);
v___x_983_ = lean_apply_1(v_p_977_, v_head_981_);
v___x_984_ = lean_unbox(v___x_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; 
v___x_985_ = lean_array_push(v_a_980_, v_head_981_);
v_a_979_ = v_tail_982_;
v_a_980_ = v___x_985_;
goto _start;
}
else
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v___x_990_; 
lean_dec(v_head_981_);
lean_dec_ref(v_p_977_);
v___x_987_ = lean_array_get_size(v_a_980_);
v___x_988_ = lean_unsigned_to_nat(0u);
v___x_989_ = ((lean_object*)(l_List_foldrTR___redArg___closed__9));
v___x_990_ = lean_nat_dec_lt(v___x_988_, v___x_987_);
if (v___x_990_ == 0)
{
lean_dec_ref(v_a_980_);
return v_tail_982_;
}
else
{
lean_object* v___f_991_; size_t v___x_992_; size_t v___x_993_; lean_object* v___x_994_; 
v___f_991_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_replaceTR_go___redArg___closed__0));
v___x_992_ = lean_usize_of_nat(v___x_987_);
v___x_993_ = ((size_t)0ULL);
v___x_994_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_989_, v___f_991_, v_a_980_, v___x_992_, v___x_993_, v_tail_982_);
return v___x_994_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg___boxed(lean_object* v_p_995_, lean_object* v_l_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_995_, v_l_996_, v_a_997_, v_a_998_);
lean_dec(v_l_996_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go(lean_object* v_00_u03b1_1000_, lean_object* v_p_1001_, lean_object* v_l_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_){
_start:
{
lean_object* v___x_1005_; 
v___x_1005_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_1001_, v_l_1002_, v_a_1003_, v_a_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_erasePTR_go___boxed(lean_object* v_00_u03b1_1006_, lean_object* v_p_1007_, lean_object* v_l_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go(v_00_u03b1_1006_, v_p_1007_, v_l_1008_, v_a_1009_, v_a_1010_);
lean_dec(v_l_1008_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_List_erasePTR___redArg(lean_object* v_p_1012_, lean_object* v_l_1013_){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_1013_);
v___x_1015_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_1012_, v_l_1013_, v_l_1013_, v___x_1014_);
lean_dec(v_l_1013_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_List_erasePTR(lean_object* v_00_u03b1_1016_, lean_object* v_p_1017_, lean_object* v_l_1018_){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_1018_);
v___x_1020_ = l___private_Init_Data_List_Impl_0__List_erasePTR_go___redArg(v_p_1017_, v_l_1018_, v_l_1018_, v___x_1019_);
lean_dec(v_l_1018_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(lean_object* v_l_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
if (lean_obj_tag(v_a_1022_) == 0)
{
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_inc(v_l_1021_);
return v_l_1021_;
}
else
{
lean_object* v_head_1025_; lean_object* v_tail_1026_; lean_object* v_zero_1027_; uint8_t v_isZero_1028_; 
v_head_1025_ = lean_ctor_get(v_a_1022_, 0);
lean_inc(v_head_1025_);
v_tail_1026_ = lean_ctor_get(v_a_1022_, 1);
lean_inc(v_tail_1026_);
lean_dec_ref_known(v_a_1022_, 2);
v_zero_1027_ = lean_unsigned_to_nat(0u);
v_isZero_1028_ = lean_nat_dec_eq(v_a_1023_, v_zero_1027_);
if (v_isZero_1028_ == 1)
{
lean_object* v___x_1029_; uint8_t v___x_1030_; 
lean_dec(v_head_1025_);
lean_dec(v_a_1023_);
v___x_1029_ = lean_array_get_size(v_a_1024_);
v___x_1030_ = lean_nat_dec_lt(v_zero_1027_, v___x_1029_);
if (v___x_1030_ == 0)
{
lean_dec_ref(v_a_1024_);
return v_tail_1026_;
}
else
{
size_t v___x_1031_; size_t v___x_1032_; lean_object* v___x_1033_; 
v___x_1031_ = lean_usize_of_nat(v___x_1029_);
v___x_1032_ = ((size_t)0ULL);
v___x_1033_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_1024_, v___x_1031_, v___x_1032_, v_tail_1026_);
lean_dec_ref(v_a_1024_);
return v___x_1033_;
}
}
else
{
lean_object* v_one_1034_; lean_object* v_n_1035_; lean_object* v___x_1036_; 
v_one_1034_ = lean_unsigned_to_nat(1u);
v_n_1035_ = lean_nat_sub(v_a_1023_, v_one_1034_);
lean_dec(v_a_1023_);
v___x_1036_ = lean_array_push(v_a_1024_, v_head_1025_);
v_a_1022_ = v_tail_1026_;
v_a_1023_ = v_n_1035_;
v_a_1024_ = v___x_1036_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg___boxed(lean_object* v_l_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_1038_, v_a_1039_, v_a_1040_, v_a_1041_);
lean_dec(v_l_1038_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_object* v_00_u03b1_1043_, lean_object* v_l_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_1044_, v_a_1045_, v_a_1046_, v_a_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___boxed(lean_object* v_00_u03b1_1049_, lean_object* v_l_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(v_00_u03b1_1049_, v_l_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
lean_dec(v_l_1050_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_List_eraseIdxTR___redArg(lean_object* v_l_1055_, lean_object* v_n_1056_){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_1055_);
v___x_1058_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_1055_, v_l_1055_, v_n_1056_, v___x_1057_);
lean_dec(v_l_1055_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_List_eraseIdxTR(lean_object* v_00_u03b1_1059_, lean_object* v_l_1060_, lean_object* v_n_1061_){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_l_1060_);
v___x_1063_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg(v_l_1060_, v_l_1060_, v_n_1061_, v___x_1062_);
lean_dec(v_l_1060_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdx_match__1_splitter___redArg(lean_object* v_x_1064_, lean_object* v_x_1065_, lean_object* v_h__1_1066_, lean_object* v_h__2_1067_, lean_object* v_h__3_1068_){
_start:
{
if (lean_obj_tag(v_x_1064_) == 0)
{
lean_object* v___x_1069_; 
lean_dec(v_h__3_1068_);
lean_dec(v_h__2_1067_);
v___x_1069_ = lean_apply_1(v_h__1_1066_, v_x_1065_);
return v___x_1069_;
}
else
{
lean_object* v_head_1070_; lean_object* v_tail_1071_; lean_object* v_zero_1072_; uint8_t v_isZero_1073_; 
lean_dec(v_h__1_1066_);
v_head_1070_ = lean_ctor_get(v_x_1064_, 0);
lean_inc(v_head_1070_);
v_tail_1071_ = lean_ctor_get(v_x_1064_, 1);
lean_inc(v_tail_1071_);
lean_dec_ref_known(v_x_1064_, 2);
v_zero_1072_ = lean_unsigned_to_nat(0u);
v_isZero_1073_ = lean_nat_dec_eq(v_x_1065_, v_zero_1072_);
if (v_isZero_1073_ == 1)
{
lean_object* v___x_1074_; 
lean_dec(v_h__3_1068_);
lean_dec(v_x_1065_);
v___x_1074_ = lean_apply_2(v_h__2_1067_, v_head_1070_, v_tail_1071_);
return v___x_1074_;
}
else
{
lean_object* v_one_1075_; lean_object* v_n_1076_; lean_object* v___x_1077_; 
lean_dec(v_h__2_1067_);
v_one_1075_ = lean_unsigned_to_nat(1u);
v_n_1076_ = lean_nat_sub(v_x_1065_, v_one_1075_);
lean_dec(v_x_1065_);
v___x_1077_ = lean_apply_3(v_h__3_1068_, v_head_1070_, v_tail_1071_, v_n_1076_);
return v___x_1077_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdx_match__1_splitter(lean_object* v_00_u03b1_1078_, lean_object* v_motive_1079_, lean_object* v_x_1080_, lean_object* v_x_1081_, lean_object* v_h__1_1082_, lean_object* v_h__2_1083_, lean_object* v_h__3_1084_){
_start:
{
if (lean_obj_tag(v_x_1080_) == 0)
{
lean_object* v___x_1085_; 
lean_dec(v_h__3_1084_);
lean_dec(v_h__2_1083_);
v___x_1085_ = lean_apply_1(v_h__1_1082_, v_x_1081_);
return v___x_1085_;
}
else
{
lean_object* v_head_1086_; lean_object* v_tail_1087_; lean_object* v_zero_1088_; uint8_t v_isZero_1089_; 
lean_dec(v_h__1_1082_);
v_head_1086_ = lean_ctor_get(v_x_1080_, 0);
lean_inc(v_head_1086_);
v_tail_1087_ = lean_ctor_get(v_x_1080_, 1);
lean_inc(v_tail_1087_);
lean_dec_ref_known(v_x_1080_, 2);
v_zero_1088_ = lean_unsigned_to_nat(0u);
v_isZero_1089_ = lean_nat_dec_eq(v_x_1081_, v_zero_1088_);
if (v_isZero_1089_ == 1)
{
lean_object* v___x_1090_; 
lean_dec(v_h__3_1084_);
lean_dec(v_x_1081_);
v___x_1090_ = lean_apply_2(v_h__2_1083_, v_head_1086_, v_tail_1087_);
return v___x_1090_;
}
else
{
lean_object* v_one_1091_; lean_object* v_n_1092_; lean_object* v___x_1093_; 
lean_dec(v_h__2_1083_);
v_one_1091_ = lean_unsigned_to_nat(1u);
v_n_1092_ = lean_nat_sub(v_x_1081_, v_one_1091_);
lean_dec(v_x_1081_);
v___x_1093_ = lean_apply_3(v_h__3_1084_, v_head_1086_, v_tail_1087_, v_n_1092_);
return v___x_1093_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_isPermTR___redArg(lean_object* v_inst_1094_, lean_object* v_x_1095_, lean_object* v_x_1096_){
_start:
{
if (lean_obj_tag(v_x_1095_) == 0)
{
uint8_t v___x_1097_; 
lean_dec_ref(v_inst_1094_);
v___x_1097_ = l_List_isEmpty___redArg(v_x_1096_);
lean_dec(v_x_1096_);
return v___x_1097_;
}
else
{
lean_object* v_head_1098_; lean_object* v_tail_1099_; uint8_t v___x_1100_; 
v_head_1098_ = lean_ctor_get(v_x_1095_, 0);
lean_inc_n(v_head_1098_, 2);
v_tail_1099_ = lean_ctor_get(v_x_1095_, 1);
lean_inc(v_tail_1099_);
lean_dec_ref_known(v_x_1095_, 2);
lean_inc(v_x_1096_);
lean_inc_ref(v_inst_1094_);
v___x_1100_ = l_List_elem___redArg(v_inst_1094_, v_head_1098_, v_x_1096_);
if (v___x_1100_ == 0)
{
lean_dec(v_tail_1099_);
lean_dec(v_head_1098_);
lean_dec(v_x_1096_);
lean_dec_ref(v_inst_1094_);
return v___x_1100_;
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1101_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
lean_inc(v_x_1096_);
lean_inc_ref(v_inst_1094_);
v___x_1102_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___redArg(v_inst_1094_, v_x_1096_, v_head_1098_, v_x_1096_, v___x_1101_);
lean_dec(v_x_1096_);
v_x_1095_ = v_tail_1099_;
v_x_1096_ = v___x_1102_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPermTR___redArg___boxed(lean_object* v_inst_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_){
_start:
{
uint8_t v_res_1107_; lean_object* v_r_1108_; 
v_res_1107_ = l_List_isPermTR___redArg(v_inst_1104_, v_x_1105_, v_x_1106_);
v_r_1108_ = lean_box(v_res_1107_);
return v_r_1108_;
}
}
LEAN_EXPORT uint8_t l_List_isPermTR(lean_object* v_00_u03b1_1109_, lean_object* v_inst_1110_, lean_object* v_x_1111_, lean_object* v_x_1112_){
_start:
{
uint8_t v___x_1113_; 
v___x_1113_ = l_List_isPermTR___redArg(v_inst_1110_, v_x_1111_, v_x_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_List_isPermTR___boxed(lean_object* v_00_u03b1_1114_, lean_object* v_inst_1115_, lean_object* v_x_1116_, lean_object* v_x_1117_){
_start:
{
uint8_t v_res_1118_; lean_object* v_r_1119_; 
v_res_1118_ = l_List_isPermTR(v_00_u03b1_1114_, v_inst_1115_, v_x_1116_, v_x_1117_);
v_r_1119_ = lean_box(v_res_1118_);
return v_r_1119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_reverseAux_match__1_splitter___redArg(lean_object* v_x_1120_, lean_object* v_x_1121_, lean_object* v_h__1_1122_, lean_object* v_h__2_1123_){
_start:
{
if (lean_obj_tag(v_x_1120_) == 0)
{
lean_object* v___x_1124_; 
lean_dec(v_h__2_1123_);
v___x_1124_ = lean_apply_1(v_h__1_1122_, v_x_1121_);
return v___x_1124_;
}
else
{
lean_object* v_head_1125_; lean_object* v_tail_1126_; lean_object* v___x_1127_; 
lean_dec(v_h__1_1122_);
v_head_1125_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_head_1125_);
v_tail_1126_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_tail_1126_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1127_ = lean_apply_3(v_h__2_1123_, v_head_1125_, v_tail_1126_, v_x_1121_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_reverseAux_match__1_splitter(lean_object* v_00_u03b1_1128_, lean_object* v_motive_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_, lean_object* v_h__1_1132_, lean_object* v_h__2_1133_){
_start:
{
if (lean_obj_tag(v_x_1130_) == 0)
{
lean_object* v___x_1134_; 
lean_dec(v_h__2_1133_);
v___x_1134_ = lean_apply_1(v_h__1_1132_, v_x_1131_);
return v___x_1134_;
}
else
{
lean_object* v_head_1135_; lean_object* v_tail_1136_; lean_object* v___x_1137_; 
lean_dec(v_h__1_1132_);
v_head_1135_ = lean_ctor_get(v_x_1130_, 0);
lean_inc(v_head_1135_);
v_tail_1136_ = lean_ctor_get(v_x_1130_, 1);
lean_inc(v_tail_1136_);
lean_dec_ref_known(v_x_1130_, 2);
v___x_1137_ = lean_apply_3(v_h__2_1133_, v_head_1135_, v_tail_1136_, v_x_1131_);
return v___x_1137_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_isPermTR_match__1_splitter___redArg(lean_object* v_x_1138_, lean_object* v_x_1139_, lean_object* v_h__1_1140_, lean_object* v_h__2_1141_){
_start:
{
if (lean_obj_tag(v_x_1138_) == 0)
{
lean_object* v___x_1142_; 
lean_dec(v_h__2_1141_);
v___x_1142_ = lean_apply_1(v_h__1_1140_, v_x_1139_);
return v___x_1142_;
}
else
{
lean_object* v_head_1143_; lean_object* v_tail_1144_; lean_object* v___x_1145_; 
lean_dec(v_h__1_1140_);
v_head_1143_ = lean_ctor_get(v_x_1138_, 0);
lean_inc(v_head_1143_);
v_tail_1144_ = lean_ctor_get(v_x_1138_, 1);
lean_inc(v_tail_1144_);
lean_dec_ref_known(v_x_1138_, 2);
v___x_1145_ = lean_apply_3(v_h__2_1141_, v_head_1143_, v_tail_1144_, v_x_1139_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_isPermTR_match__1_splitter(lean_object* v_00_u03b1_1146_, lean_object* v_motive_1147_, lean_object* v_x_1148_, lean_object* v_x_1149_, lean_object* v_h__1_1150_, lean_object* v_h__2_1151_){
_start:
{
if (lean_obj_tag(v_x_1148_) == 0)
{
lean_object* v___x_1152_; 
lean_dec(v_h__2_1151_);
v___x_1152_ = lean_apply_1(v_h__1_1150_, v_x_1149_);
return v___x_1152_;
}
else
{
lean_object* v_head_1153_; lean_object* v_tail_1154_; lean_object* v___x_1155_; 
lean_dec(v_h__1_1150_);
v_head_1153_ = lean_ctor_get(v_x_1148_, 0);
lean_inc(v_head_1153_);
v_tail_1154_ = lean_ctor_get(v_x_1148_, 1);
lean_inc(v_tail_1154_);
lean_dec_ref_known(v_x_1148_, 2);
v___x_1155_ = lean_apply_3(v_h__2_1151_, v_head_1153_, v_tail_1154_, v_x_1149_);
return v___x_1155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(lean_object* v_f_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
if (lean_obj_tag(v_a_1157_) == 0)
{
lean_object* v___x_1160_; 
lean_dec(v_a_1158_);
lean_dec(v_f_1156_);
v___x_1160_ = lean_array_to_list(v_a_1159_);
return v___x_1160_;
}
else
{
if (lean_obj_tag(v_a_1158_) == 0)
{
lean_object* v___x_1161_; 
lean_dec_ref_known(v_a_1157_, 2);
lean_dec(v_f_1156_);
v___x_1161_ = lean_array_to_list(v_a_1159_);
return v___x_1161_;
}
else
{
lean_object* v_head_1162_; lean_object* v_tail_1163_; lean_object* v_head_1164_; lean_object* v_tail_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v_head_1162_ = lean_ctor_get(v_a_1157_, 0);
lean_inc(v_head_1162_);
v_tail_1163_ = lean_ctor_get(v_a_1157_, 1);
lean_inc(v_tail_1163_);
lean_dec_ref_known(v_a_1157_, 2);
v_head_1164_ = lean_ctor_get(v_a_1158_, 0);
lean_inc(v_head_1164_);
v_tail_1165_ = lean_ctor_get(v_a_1158_, 1);
lean_inc(v_tail_1165_);
lean_dec_ref_known(v_a_1158_, 2);
lean_inc(v_f_1156_);
v___x_1166_ = lean_apply_2(v_f_1156_, v_head_1162_, v_head_1164_);
v___x_1167_ = lean_array_push(v_a_1159_, v___x_1166_);
v_a_1157_ = v_tail_1163_;
v_a_1158_ = v_tail_1165_;
v_a_1159_ = v___x_1167_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object* v_00_u03b1_1169_, lean_object* v_00_u03b2_1170_, lean_object* v_00_u03b3_1171_, lean_object* v_f_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_1172_, v_a_1173_, v_a_1174_, v_a_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithTR___redArg(lean_object* v_f_1177_, lean_object* v_as_1178_, lean_object* v_bs_1179_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_1181_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_1177_, v_as_1178_, v_bs_1179_, v___x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithTR(lean_object* v_00_u03b1_1182_, lean_object* v_00_u03b2_1183_, lean_object* v_00_u03b3_1184_, lean_object* v_f_1185_, lean_object* v_as_1186_, lean_object* v_bs_1187_){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_1189_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v_f_1185_, v_as_1186_, v_bs_1187_, v___x_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go_match__1_splitter___redArg(lean_object* v_x_1190_, lean_object* v_x_1191_, lean_object* v_x_1192_, lean_object* v_h__1_1193_, lean_object* v_h__2_1194_){
_start:
{
if (lean_obj_tag(v_x_1190_) == 0)
{
lean_object* v___x_1195_; 
lean_dec(v_h__1_1193_);
v___x_1195_ = lean_apply_4(v_h__2_1194_, v_x_1190_, v_x_1191_, v_x_1192_, lean_box(0));
return v___x_1195_;
}
else
{
if (lean_obj_tag(v_x_1191_) == 0)
{
lean_object* v___x_1196_; 
lean_dec(v_h__1_1193_);
v___x_1196_ = lean_apply_4(v_h__2_1194_, v_x_1190_, v_x_1191_, v_x_1192_, lean_box(0));
return v___x_1196_;
}
else
{
lean_object* v_head_1197_; lean_object* v_tail_1198_; lean_object* v_head_1199_; lean_object* v_tail_1200_; lean_object* v___x_1201_; 
lean_dec(v_h__2_1194_);
v_head_1197_ = lean_ctor_get(v_x_1190_, 0);
lean_inc(v_head_1197_);
v_tail_1198_ = lean_ctor_get(v_x_1190_, 1);
lean_inc(v_tail_1198_);
lean_dec_ref_known(v_x_1190_, 2);
v_head_1199_ = lean_ctor_get(v_x_1191_, 0);
lean_inc(v_head_1199_);
v_tail_1200_ = lean_ctor_get(v_x_1191_, 1);
lean_inc(v_tail_1200_);
lean_dec_ref_known(v_x_1191_, 2);
v___x_1201_ = lean_apply_5(v_h__1_1193_, v_head_1197_, v_tail_1198_, v_head_1199_, v_tail_1200_, v_x_1192_);
return v___x_1201_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go_match__1_splitter(lean_object* v_00_u03b1_1202_, lean_object* v_00_u03b2_1203_, lean_object* v_00_u03b3_1204_, lean_object* v_motive_1205_, lean_object* v_x_1206_, lean_object* v_x_1207_, lean_object* v_x_1208_, lean_object* v_h__1_1209_, lean_object* v_h__2_1210_){
_start:
{
if (lean_obj_tag(v_x_1206_) == 0)
{
lean_object* v___x_1211_; 
lean_dec(v_h__1_1209_);
v___x_1211_ = lean_apply_4(v_h__2_1210_, v_x_1206_, v_x_1207_, v_x_1208_, lean_box(0));
return v___x_1211_;
}
else
{
if (lean_obj_tag(v_x_1207_) == 0)
{
lean_object* v___x_1212_; 
lean_dec(v_h__1_1209_);
v___x_1212_ = lean_apply_4(v_h__2_1210_, v_x_1206_, v_x_1207_, v_x_1208_, lean_box(0));
return v___x_1212_;
}
else
{
lean_object* v_head_1213_; lean_object* v_tail_1214_; lean_object* v_head_1215_; lean_object* v_tail_1216_; lean_object* v___x_1217_; 
lean_dec(v_h__2_1210_);
v_head_1213_ = lean_ctor_get(v_x_1206_, 0);
lean_inc(v_head_1213_);
v_tail_1214_ = lean_ctor_get(v_x_1206_, 1);
lean_inc(v_tail_1214_);
lean_dec_ref_known(v_x_1206_, 2);
v_head_1215_ = lean_ctor_get(v_x_1207_, 0);
lean_inc(v_head_1215_);
v_tail_1216_ = lean_ctor_get(v_x_1207_, 1);
lean_inc(v_tail_1216_);
lean_dec_ref_known(v_x_1207_, 2);
v___x_1217_ = lean_apply_5(v_h__1_1209_, v_head_1213_, v_tail_1214_, v_head_1215_, v_tail_1216_, v_x_1208_);
return v___x_1217_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipTR___redArg___lam__0(lean_object* v_fst_1218_, lean_object* v_snd_1219_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1220_, 0, v_fst_1218_);
lean_ctor_set(v___x_1220_, 1, v_snd_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_List_zipTR___redArg(lean_object* v_xs_1224_, lean_object* v_ys_1225_){
_start:
{
lean_object* v___f_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___f_1226_ = ((lean_object*)(l_List_zipTR___redArg___closed__0));
v___x_1227_ = ((lean_object*)(l_List_zipTR___redArg___closed__1));
v___x_1228_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v___f_1226_, v_xs_1224_, v_ys_1225_, v___x_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_List_zipTR(lean_object* v_00_u03b1_1229_, lean_object* v_00_u03b2_1230_, lean_object* v_xs_1231_, lean_object* v_ys_1232_){
_start:
{
lean_object* v___f_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___f_1233_ = ((lean_object*)(l_List_zipTR___redArg___closed__0));
v___x_1234_ = ((lean_object*)(l_List_zipTR___redArg___closed__1));
v___x_1235_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg(v___f_1233_, v_xs_1231_, v_ys_1232_, v___x_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(lean_object* v_as_1236_, size_t v_i_1237_, size_t v_stop_1238_, lean_object* v_b_1239_){
_start:
{
uint8_t v___x_1240_; 
v___x_1240_ = lean_usize_dec_eq(v_i_1237_, v_stop_1238_);
if (v___x_1240_ == 0)
{
size_t v___x_1241_; size_t v___x_1242_; lean_object* v___x_1243_; lean_object* v_fst_1244_; lean_object* v_snd_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1263_; 
v___x_1241_ = ((size_t)1ULL);
v___x_1242_ = lean_usize_sub(v_i_1237_, v___x_1241_);
v___x_1243_ = lean_array_uget(v_as_1236_, v___x_1242_);
v_fst_1244_ = lean_ctor_get(v___x_1243_, 0);
v_snd_1245_ = lean_ctor_get(v___x_1243_, 1);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1247_ = v___x_1243_;
v_isShared_1248_ = v_isSharedCheck_1263_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_snd_1245_);
lean_inc(v_fst_1244_);
lean_dec(v___x_1243_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1263_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v_fst_1249_; lean_object* v_snd_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1262_; 
v_fst_1249_ = lean_ctor_get(v_b_1239_, 0);
v_snd_1250_ = lean_ctor_get(v_b_1239_, 1);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_b_1239_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1252_ = v_b_1239_;
v_isShared_1253_ = v_isSharedCheck_1262_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_snd_1250_);
lean_inc(v_fst_1249_);
lean_dec(v_b_1239_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1262_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1248_ == 0)
{
lean_ctor_set_tag(v___x_1247_, 1);
lean_ctor_set(v___x_1247_, 1, v_fst_1249_);
v___x_1255_ = v___x_1247_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_fst_1244_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_fst_1249_);
v___x_1255_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
lean_object* v___x_1256_; lean_object* v___x_1258_; 
v___x_1256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_snd_1245_);
lean_ctor_set(v___x_1256_, 1, v_snd_1250_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 1, v___x_1256_);
lean_ctor_set(v___x_1252_, 0, v___x_1255_);
v___x_1258_ = v___x_1252_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v___x_1255_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v___x_1256_);
v___x_1258_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
v_i_1237_ = v___x_1242_;
v_b_1239_ = v___x_1258_;
goto _start;
}
}
}
}
}
else
{
return v_b_1239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg___boxed(lean_object* v_as_1264_, lean_object* v_i_1265_, lean_object* v_stop_1266_, lean_object* v_b_1267_){
_start:
{
size_t v_i_boxed_1268_; size_t v_stop_boxed_1269_; lean_object* v_res_1270_; 
v_i_boxed_1268_ = lean_unbox_usize(v_i_1265_);
lean_dec(v_i_1265_);
v_stop_boxed_1269_ = lean_unbox_usize(v_stop_1266_);
lean_dec(v_stop_1266_);
v_res_1270_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v_as_1264_, v_i_boxed_1268_, v_stop_boxed_1269_, v_b_1267_);
lean_dec_ref(v_as_1264_);
return v_res_1270_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(lean_object* v_init_1271_, lean_object* v_l_1272_){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1273_ = lean_array_mk(v_l_1272_);
v___x_1274_ = lean_array_get_size(v___x_1273_);
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = lean_nat_dec_lt(v___x_1275_, v___x_1274_);
if (v___x_1276_ == 0)
{
lean_dec_ref(v___x_1273_);
return v_init_1271_;
}
else
{
size_t v___x_1277_; size_t v___x_1278_; lean_object* v___x_1279_; 
v___x_1277_ = lean_usize_of_nat(v___x_1274_);
v___x_1278_ = ((size_t)0ULL);
v___x_1279_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v___x_1273_, v___x_1277_, v___x_1278_, v_init_1271_);
lean_dec_ref(v___x_1273_);
return v___x_1279_;
}
}
}
LEAN_EXPORT lean_object* l_List_unzipTR___redArg(lean_object* v_l_1282_){
_start:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = ((lean_object*)(l_List_unzipTR___redArg___closed__0));
v___x_1284_ = l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(v___x_1283_, v_l_1282_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_List_unzipTR(lean_object* v_00_u03b1_1285_, lean_object* v_00_u03b2_1286_, lean_object* v_l_1287_){
_start:
{
lean_object* v___x_1288_; 
v___x_1288_ = l_List_unzipTR___redArg(v_l_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_unzipTR_spec__0(lean_object* v_00_u03b1_1289_, lean_object* v_00_u03b2_1290_, lean_object* v_init_1291_, lean_object* v_l_1292_){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = l_List_foldrTR___at___00List_unzipTR_spec__0___redArg(v_init_1291_, v_l_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0(lean_object* v_00_u03b1_1294_, lean_object* v_00_u03b2_1295_, lean_object* v_as_1296_, size_t v_i_1297_, size_t v_stop_1298_, lean_object* v_b_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___redArg(v_as_1296_, v_i_1297_, v_stop_1298_, v_b_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1301_, lean_object* v_00_u03b2_1302_, lean_object* v_as_1303_, lean_object* v_i_1304_, lean_object* v_stop_1305_, lean_object* v_b_1306_){
_start:
{
size_t v_i_boxed_1307_; size_t v_stop_boxed_1308_; lean_object* v_res_1309_; 
v_i_boxed_1307_ = lean_unbox_usize(v_i_1304_);
lean_dec(v_i_1304_);
v_stop_boxed_1308_ = lean_unbox_usize(v_stop_1305_);
lean_dec(v_stop_1305_);
v_res_1309_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_unzipTR_spec__0_spec__0(v_00_u03b1_1301_, v_00_u03b2_1302_, v_as_1303_, v_i_boxed_1307_, v_stop_boxed_1308_, v_b_1306_);
lean_dec_ref(v_as_1303_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(lean_object* v_as_1310_, size_t v_i_1311_, size_t v_stop_1312_, lean_object* v_b_1313_){
_start:
{
uint8_t v___x_1314_; 
v___x_1314_ = lean_usize_dec_eq(v_i_1311_, v_stop_1312_);
if (v___x_1314_ == 0)
{
lean_object* v_fst_1315_; lean_object* v_snd_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1331_; 
v_fst_1315_ = lean_ctor_get(v_b_1313_, 0);
v_snd_1316_ = lean_ctor_get(v_b_1313_, 1);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_b_1313_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1318_ = v_b_1313_;
v_isShared_1319_ = v_isSharedCheck_1331_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_snd_1316_);
lean_inc(v_fst_1315_);
lean_dec(v_b_1313_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1331_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
size_t v___x_1320_; size_t v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1326_; 
v___x_1320_ = ((size_t)1ULL);
v___x_1321_ = lean_usize_sub(v_i_1311_, v___x_1320_);
v___x_1322_ = lean_array_uget_borrowed(v_as_1310_, v___x_1321_);
v___x_1323_ = lean_unsigned_to_nat(1u);
v___x_1324_ = lean_nat_sub(v_fst_1315_, v___x_1323_);
lean_dec(v_fst_1315_);
lean_inc(v___x_1324_);
lean_inc(v___x_1322_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v___x_1324_);
lean_ctor_set(v___x_1318_, 0, v___x_1322_);
v___x_1326_ = v___x_1318_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v___x_1324_);
v___x_1326_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
lean_ctor_set(v___x_1327_, 1, v_snd_1316_);
v___x_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1324_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
v_i_1311_ = v___x_1321_;
v_b_1313_ = v___x_1328_;
goto _start;
}
}
}
else
{
return v_b_1313_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg___boxed(lean_object* v_as_1332_, lean_object* v_i_1333_, lean_object* v_stop_1334_, lean_object* v_b_1335_){
_start:
{
size_t v_i_boxed_1336_; size_t v_stop_boxed_1337_; lean_object* v_res_1338_; 
v_i_boxed_1336_ = lean_unbox_usize(v_i_1333_);
lean_dec(v_i_1333_);
v_stop_boxed_1337_ = lean_unbox_usize(v_stop_1334_);
lean_dec(v_stop_1334_);
v_res_1338_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_1332_, v_i_boxed_1336_, v_stop_boxed_1337_, v_b_1335_);
lean_dec_ref(v_as_1332_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg(lean_object* v_l_1339_, lean_object* v_n_1340_){
_start:
{
lean_object* v_as_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_as_1341_ = lean_array_mk(v_l_1339_);
v___x_1342_ = lean_array_get_size(v_as_1341_);
v___x_1343_ = lean_box(0);
v___x_1344_ = lean_unsigned_to_nat(0u);
v___x_1345_ = lean_nat_dec_lt(v___x_1344_, v___x_1342_);
if (v___x_1345_ == 0)
{
lean_dec_ref(v_as_1341_);
return v___x_1343_;
}
else
{
lean_object* v___x_1346_; lean_object* v___x_1347_; size_t v___x_1348_; size_t v___x_1349_; lean_object* v___x_1350_; lean_object* v_snd_1351_; 
v___x_1346_ = lean_nat_add(v_n_1340_, v___x_1342_);
v___x_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1346_);
lean_ctor_set(v___x_1347_, 1, v___x_1343_);
v___x_1348_ = lean_usize_of_nat(v___x_1342_);
v___x_1349_ = ((size_t)0ULL);
v___x_1350_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_1341_, v___x_1348_, v___x_1349_, v___x_1347_);
lean_dec_ref(v_as_1341_);
v_snd_1351_ = lean_ctor_get(v___x_1350_, 1);
lean_inc(v_snd_1351_);
lean_dec_ref(v___x_1350_);
return v_snd_1351_;
}
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___redArg___boxed(lean_object* v_l_1352_, lean_object* v_n_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_List_zipIdxTR___redArg(v_l_1352_, v_n_1353_);
lean_dec(v_n_1353_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR(lean_object* v_00_u03b1_1355_, lean_object* v_l_1356_, lean_object* v_n_1357_){
_start:
{
lean_object* v___x_1358_; 
v___x_1358_ = l_List_zipIdxTR___redArg(v_l_1356_, v_n_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_List_zipIdxTR___boxed(lean_object* v_00_u03b1_1359_, lean_object* v_l_1360_, lean_object* v_n_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l_List_zipIdxTR(v_00_u03b1_1359_, v_l_1360_, v_n_1361_);
lean_dec(v_n_1361_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0(lean_object* v_00_u03b1_1363_, lean_object* v_as_1364_, size_t v_i_1365_, size_t v_stop_1366_, lean_object* v_b_1367_){
_start:
{
lean_object* v___x_1368_; 
v___x_1368_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___redArg(v_as_1364_, v_i_1365_, v_stop_1366_, v_b_1367_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0___boxed(lean_object* v_00_u03b1_1369_, lean_object* v_as_1370_, lean_object* v_i_1371_, lean_object* v_stop_1372_, lean_object* v_b_1373_){
_start:
{
size_t v_i_boxed_1374_; size_t v_stop_boxed_1375_; lean_object* v_res_1376_; 
v_i_boxed_1374_ = lean_unbox_usize(v_i_1371_);
lean_dec(v_i_1371_);
v_stop_boxed_1375_ = lean_unbox_usize(v_stop_1372_);
lean_dec(v_stop_1372_);
v_res_1376_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_zipIdxTR_spec__0(v_00_u03b1_1369_, v_as_1370_, v_i_boxed_1374_, v_stop_boxed_1375_, v_b_1373_);
lean_dec_ref(v_as_1370_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findIdx_go_match__1_splitter___redArg(lean_object* v_x_1377_, lean_object* v_x_1378_, lean_object* v_h__1_1379_, lean_object* v_h__2_1380_){
_start:
{
if (lean_obj_tag(v_x_1377_) == 0)
{
lean_object* v___x_1381_; 
lean_dec(v_h__2_1380_);
v___x_1381_ = lean_apply_1(v_h__1_1379_, v_x_1378_);
return v___x_1381_;
}
else
{
lean_object* v_head_1382_; lean_object* v_tail_1383_; lean_object* v___x_1384_; 
lean_dec(v_h__1_1379_);
v_head_1382_ = lean_ctor_get(v_x_1377_, 0);
lean_inc(v_head_1382_);
v_tail_1383_ = lean_ctor_get(v_x_1377_, 1);
lean_inc(v_tail_1383_);
lean_dec_ref_known(v_x_1377_, 2);
v___x_1384_ = lean_apply_3(v_h__2_1380_, v_head_1382_, v_tail_1383_, v_x_1378_);
return v___x_1384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_findIdx_go_match__1_splitter(lean_object* v_00_u03b1_1385_, lean_object* v_motive_1386_, lean_object* v_x_1387_, lean_object* v_x_1388_, lean_object* v_h__1_1389_, lean_object* v_h__2_1390_){
_start:
{
if (lean_obj_tag(v_x_1387_) == 0)
{
lean_object* v___x_1391_; 
lean_dec(v_h__2_1390_);
v___x_1391_ = lean_apply_1(v_h__1_1389_, v_x_1388_);
return v___x_1391_;
}
else
{
lean_object* v_head_1392_; lean_object* v_tail_1393_; lean_object* v___x_1394_; 
lean_dec(v_h__1_1389_);
v_head_1392_ = lean_ctor_get(v_x_1387_, 0);
lean_inc(v_head_1392_);
v_tail_1393_ = lean_ctor_get(v_x_1387_, 1);
lean_inc(v_tail_1393_);
lean_dec_ref_known(v_x_1387_, 2);
v___x_1394_ = lean_apply_3(v_h__2_1390_, v_head_1392_, v_tail_1393_, v_x_1388_);
return v___x_1394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(lean_object* v_sep_1395_, lean_object* v_as_1396_, size_t v_i_1397_, size_t v_stop_1398_, lean_object* v_b_1399_){
_start:
{
uint8_t v___x_1400_; 
v___x_1400_ = lean_usize_dec_eq(v_i_1397_, v_stop_1398_);
if (v___x_1400_ == 0)
{
size_t v___x_1401_; size_t v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1401_ = ((size_t)1ULL);
v___x_1402_ = lean_usize_sub(v_i_1397_, v___x_1401_);
v___x_1403_ = lean_array_uget_borrowed(v_as_1396_, v___x_1402_);
lean_inc(v___x_1403_);
v___x_1404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
lean_ctor_set(v___x_1404_, 1, v_b_1399_);
lean_inc(v_sep_1395_);
v___x_1405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1405_, 0, v_sep_1395_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
v_i_1397_ = v___x_1402_;
v_b_1399_ = v___x_1405_;
goto _start;
}
else
{
lean_dec(v_sep_1395_);
return v_b_1399_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg___boxed(lean_object* v_sep_1407_, lean_object* v_as_1408_, lean_object* v_i_1409_, lean_object* v_stop_1410_, lean_object* v_b_1411_){
_start:
{
size_t v_i_boxed_1412_; size_t v_stop_boxed_1413_; lean_object* v_res_1414_; 
v_i_boxed_1412_ = lean_unbox_usize(v_i_1409_);
lean_dec(v_i_1409_);
v_stop_boxed_1413_ = lean_unbox_usize(v_stop_1410_);
lean_dec(v_stop_1410_);
v_res_1414_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1407_, v_as_1408_, v_i_boxed_1412_, v_stop_boxed_1413_, v_b_1411_);
lean_dec_ref(v_as_1408_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(lean_object* v_sep_1415_, lean_object* v_init_1416_, lean_object* v_l_1417_){
_start:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; 
v___x_1418_ = lean_array_mk(v_l_1417_);
v___x_1419_ = lean_array_get_size(v___x_1418_);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_nat_dec_lt(v___x_1420_, v___x_1419_);
if (v___x_1421_ == 0)
{
lean_dec_ref(v___x_1418_);
lean_dec(v_sep_1415_);
return v_init_1416_;
}
else
{
size_t v___x_1422_; size_t v___x_1423_; lean_object* v___x_1424_; 
v___x_1422_ = lean_usize_of_nat(v___x_1419_);
v___x_1423_ = ((size_t)0ULL);
v___x_1424_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1415_, v___x_1418_, v___x_1422_, v___x_1423_, v_init_1416_);
lean_dec_ref(v___x_1418_);
return v___x_1424_;
}
}
}
LEAN_EXPORT lean_object* l_List_intersperseTR___redArg(lean_object* v_sep_1425_, lean_object* v_x_1426_){
_start:
{
if (lean_obj_tag(v_x_1426_) == 0)
{
lean_dec(v_sep_1425_);
return v_x_1426_;
}
else
{
lean_object* v_tail_1427_; 
v_tail_1427_ = lean_ctor_get(v_x_1426_, 1);
lean_inc(v_tail_1427_);
if (lean_obj_tag(v_tail_1427_) == 0)
{
lean_dec(v_sep_1425_);
return v_x_1426_;
}
else
{
lean_object* v_head_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1447_; 
v_head_1428_ = lean_ctor_get(v_x_1426_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_x_1426_);
if (v_isSharedCheck_1447_ == 0)
{
lean_object* v_unused_1448_; 
v_unused_1448_ = lean_ctor_get(v_x_1426_, 1);
lean_dec(v_unused_1448_);
v___x_1430_ = v_x_1426_;
v_isShared_1431_ = v_isSharedCheck_1447_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_head_1428_);
lean_dec(v_x_1426_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1447_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v_head_1432_; lean_object* v_tail_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1446_; 
v_head_1432_ = lean_ctor_get(v_tail_1427_, 0);
v_tail_1433_ = lean_ctor_get(v_tail_1427_, 1);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_tail_1427_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1435_ = v_tail_1427_;
v_isShared_1436_ = v_isSharedCheck_1446_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_tail_1433_);
lean_inc(v_head_1432_);
lean_dec(v_tail_1427_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1446_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1437_ = lean_box(0);
lean_inc(v_sep_1425_);
v___x_1438_ = l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(v_sep_1425_, v___x_1437_, v_tail_1433_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 1, v___x_1438_);
v___x_1440_ = v___x_1435_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_head_1432_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1442_; 
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 1, v___x_1440_);
lean_ctor_set(v___x_1430_, 0, v_sep_1425_);
v___x_1442_ = v___x_1430_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_sep_1425_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v___x_1440_);
v___x_1442_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1443_, 0, v_head_1428_);
lean_ctor_set(v___x_1443_, 1, v___x_1442_);
return v___x_1443_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_intersperseTR(lean_object* v_00_u03b1_1449_, lean_object* v_sep_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_List_intersperseTR___redArg(v_sep_1450_, v_x_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00List_intersperseTR_spec__0(lean_object* v_00_u03b1_1453_, lean_object* v_sep_1454_, lean_object* v_init_1455_, lean_object* v_l_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_List_foldrTR___at___00List_intersperseTR_spec__0___redArg(v_sep_1454_, v_init_1455_, v_l_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(lean_object* v_00_u03b1_1458_, lean_object* v_sep_1459_, lean_object* v_as_1460_, size_t v_i_1461_, size_t v_stop_1462_, lean_object* v_b_1463_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___redArg(v_sep_1459_, v_as_1460_, v_i_1461_, v_stop_1462_, v_b_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1465_, lean_object* v_sep_1466_, lean_object* v_as_1467_, lean_object* v_i_1468_, lean_object* v_stop_1469_, lean_object* v_b_1470_){
_start:
{
size_t v_i_boxed_1471_; size_t v_stop_boxed_1472_; lean_object* v_res_1473_; 
v_i_boxed_1471_ = lean_unbox_usize(v_i_1468_);
lean_dec(v_i_1468_);
v_stop_boxed_1472_ = lean_unbox_usize(v_stop_1469_);
lean_dec(v_stop_1469_);
v_res_1473_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_intersperseTR_spec__0_spec__0(v_00_u03b1_1465_, v_sep_1466_, v_as_1467_, v_i_boxed_1471_, v_stop_boxed_1472_, v_b_1470_);
lean_dec_ref(v_as_1467_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intersperseTR_match__1_splitter___redArg(lean_object* v_x_1474_, lean_object* v_h__1_1475_, lean_object* v_h__2_1476_, lean_object* v_h__3_1477_){
_start:
{
if (lean_obj_tag(v_x_1474_) == 0)
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_dec(v_h__3_1477_);
lean_dec(v_h__2_1476_);
v___x_1478_ = lean_box(0);
v___x_1479_ = lean_apply_1(v_h__1_1475_, v___x_1478_);
return v___x_1479_;
}
else
{
lean_object* v_tail_1480_; 
lean_dec(v_h__1_1475_);
v_tail_1480_ = lean_ctor_get(v_x_1474_, 1);
if (lean_obj_tag(v_tail_1480_) == 0)
{
lean_object* v_head_1481_; lean_object* v___x_1482_; 
lean_dec(v_h__3_1477_);
v_head_1481_ = lean_ctor_get(v_x_1474_, 0);
lean_inc(v_head_1481_);
lean_dec_ref_known(v_x_1474_, 2);
v___x_1482_ = lean_apply_1(v_h__2_1476_, v_head_1481_);
return v___x_1482_;
}
else
{
lean_object* v_head_1483_; lean_object* v_head_1484_; lean_object* v_tail_1485_; lean_object* v___x_1486_; 
lean_inc_ref(v_tail_1480_);
lean_dec(v_h__2_1476_);
v_head_1483_ = lean_ctor_get(v_x_1474_, 0);
lean_inc(v_head_1483_);
lean_dec_ref_known(v_x_1474_, 2);
v_head_1484_ = lean_ctor_get(v_tail_1480_, 0);
lean_inc(v_head_1484_);
v_tail_1485_ = lean_ctor_get(v_tail_1480_, 1);
lean_inc(v_tail_1485_);
lean_dec_ref_known(v_tail_1480_, 2);
v___x_1486_ = lean_apply_3(v_h__3_1477_, v_head_1483_, v_head_1484_, v_tail_1485_);
return v___x_1486_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intersperseTR_match__1_splitter(lean_object* v_00_u03b1_1487_, lean_object* v_motive_1488_, lean_object* v_x_1489_, lean_object* v_h__1_1490_, lean_object* v_h__2_1491_, lean_object* v_h__3_1492_){
_start:
{
if (lean_obj_tag(v_x_1489_) == 0)
{
lean_object* v___x_1493_; lean_object* v___x_1494_; 
lean_dec(v_h__3_1492_);
lean_dec(v_h__2_1491_);
v___x_1493_ = lean_box(0);
v___x_1494_ = lean_apply_1(v_h__1_1490_, v___x_1493_);
return v___x_1494_;
}
else
{
lean_object* v_tail_1495_; 
lean_dec(v_h__1_1490_);
v_tail_1495_ = lean_ctor_get(v_x_1489_, 1);
if (lean_obj_tag(v_tail_1495_) == 0)
{
lean_object* v_head_1496_; lean_object* v___x_1497_; 
lean_dec(v_h__3_1492_);
v_head_1496_ = lean_ctor_get(v_x_1489_, 0);
lean_inc(v_head_1496_);
lean_dec_ref_known(v_x_1489_, 2);
v___x_1497_ = lean_apply_1(v_h__2_1491_, v_head_1496_);
return v___x_1497_;
}
else
{
lean_object* v_head_1498_; lean_object* v_head_1499_; lean_object* v_tail_1500_; lean_object* v___x_1501_; 
lean_inc_ref(v_tail_1495_);
lean_dec(v_h__2_1491_);
v_head_1498_ = lean_ctor_get(v_x_1489_, 0);
lean_inc(v_head_1498_);
lean_dec_ref_known(v_x_1489_, 2);
v_head_1499_ = lean_ctor_get(v_tail_1495_, 0);
lean_inc(v_head_1499_);
v_tail_1500_ = lean_ctor_get(v_tail_1495_, 1);
lean_inc(v_tail_1500_);
lean_dec_ref_known(v_tail_1495_, 2);
v___x_1501_ = lean_apply_3(v_h__3_1492_, v_head_1498_, v_head_1499_, v_tail_1500_);
return v___x_1501_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_dropLast_match__1_splitter___redArg(lean_object* v_x_1502_, lean_object* v_h__1_1503_, lean_object* v_h__2_1504_, lean_object* v_h__3_1505_){
_start:
{
if (lean_obj_tag(v_x_1502_) == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1507_; 
lean_dec(v_h__3_1505_);
lean_dec(v_h__2_1504_);
v___x_1506_ = lean_box(0);
v___x_1507_ = lean_apply_1(v_h__1_1503_, v___x_1506_);
return v___x_1507_;
}
else
{
lean_object* v_tail_1508_; 
lean_dec(v_h__1_1503_);
v_tail_1508_ = lean_ctor_get(v_x_1502_, 1);
if (lean_obj_tag(v_tail_1508_) == 0)
{
lean_object* v_head_1509_; lean_object* v___x_1510_; 
lean_dec(v_h__3_1505_);
v_head_1509_ = lean_ctor_get(v_x_1502_, 0);
lean_inc(v_head_1509_);
lean_dec_ref_known(v_x_1502_, 2);
v___x_1510_ = lean_apply_1(v_h__2_1504_, v_head_1509_);
return v___x_1510_;
}
else
{
lean_object* v_head_1511_; lean_object* v___x_1512_; 
lean_inc_ref(v_tail_1508_);
lean_dec(v_h__2_1504_);
v_head_1511_ = lean_ctor_get(v_x_1502_, 0);
lean_inc(v_head_1511_);
lean_dec_ref_known(v_x_1502_, 2);
v___x_1512_ = lean_apply_3(v_h__3_1505_, v_head_1511_, v_tail_1508_, lean_box(0));
return v___x_1512_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_dropLast_match__1_splitter(lean_object* v_00_u03b1_1513_, lean_object* v_motive_1514_, lean_object* v_x_1515_, lean_object* v_h__1_1516_, lean_object* v_h__2_1517_, lean_object* v_h__3_1518_){
_start:
{
if (lean_obj_tag(v_x_1515_) == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec(v_h__3_1518_);
lean_dec(v_h__2_1517_);
v___x_1519_ = lean_box(0);
v___x_1520_ = lean_apply_1(v_h__1_1516_, v___x_1519_);
return v___x_1520_;
}
else
{
lean_object* v_tail_1521_; 
lean_dec(v_h__1_1516_);
v_tail_1521_ = lean_ctor_get(v_x_1515_, 1);
if (lean_obj_tag(v_tail_1521_) == 0)
{
lean_object* v_head_1522_; lean_object* v___x_1523_; 
lean_dec(v_h__3_1518_);
v_head_1522_ = lean_ctor_get(v_x_1515_, 0);
lean_inc(v_head_1522_);
lean_dec_ref_known(v_x_1515_, 2);
v___x_1523_ = lean_apply_1(v_h__2_1517_, v_head_1522_);
return v___x_1523_;
}
else
{
lean_object* v_head_1524_; lean_object* v___x_1525_; 
lean_inc_ref(v_tail_1521_);
lean_dec(v_h__2_1517_);
v_head_1524_ = lean_ctor_get(v_x_1515_, 0);
lean_inc(v_head_1524_);
lean_dec_ref_known(v_x_1515_, 2);
v___x_1525_ = lean_apply_3(v_h__3_1518_, v_head_1524_, v_tail_1521_, lean_box(0));
return v___x_1525_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(lean_object* v_sep_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_){
_start:
{
if (lean_obj_tag(v_a_1528_) == 0)
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1530_ = lean_array_get_size(v_a_1529_);
v___x_1531_ = lean_unsigned_to_nat(0u);
v___x_1532_ = lean_nat_dec_lt(v___x_1531_, v___x_1530_);
if (v___x_1532_ == 0)
{
lean_dec_ref(v_a_1529_);
return v_a_1527_;
}
else
{
size_t v___x_1533_; size_t v___x_1534_; lean_object* v___x_1535_; 
v___x_1533_ = lean_usize_of_nat(v___x_1530_);
v___x_1534_ = ((size_t)0ULL);
v___x_1535_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_setTR_go_spec__0___redArg(v_a_1529_, v___x_1533_, v___x_1534_, v_a_1527_);
lean_dec_ref(v_a_1529_);
return v___x_1535_;
}
}
else
{
lean_object* v_head_1536_; lean_object* v_tail_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
v_head_1536_ = lean_ctor_get(v_a_1528_, 0);
lean_inc(v_head_1536_);
v_tail_1537_ = lean_ctor_get(v_a_1528_, 1);
lean_inc(v_tail_1537_);
lean_dec_ref_known(v_a_1528_, 2);
v___x_1538_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1529_, v_a_1527_);
v___x_1539_ = l_Array_append___redArg(v___x_1538_, v_sep_1526_);
v_a_1527_ = v_head_1536_;
v_a_1528_ = v_tail_1537_;
v_a_1529_ = v___x_1539_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg___boxed(lean_object* v_sep_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v_sep_1541_, v_a_1542_, v_a_1543_, v_a_1544_);
lean_dec_ref(v_sep_1541_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go(lean_object* v_00_u03b1_1546_, lean_object* v_sep_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v_sep_1547_, v_a_1548_, v_a_1549_, v_a_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go___boxed(lean_object* v_00_u03b1_1552_, lean_object* v_sep_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
lean_object* v_res_1557_; 
v_res_1557_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go(v_00_u03b1_1552_, v_sep_1553_, v_a_1554_, v_a_1555_, v_a_1556_);
lean_dec_ref(v_sep_1553_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l_List_intercalateTR___redArg(lean_object* v_sep_1558_, lean_object* v_x_1559_){
_start:
{
if (lean_obj_tag(v_x_1559_) == 0)
{
lean_object* v___x_1560_; 
lean_dec(v_sep_1558_);
v___x_1560_ = lean_box(0);
return v___x_1560_;
}
else
{
lean_object* v_tail_1561_; 
v_tail_1561_ = lean_ctor_get(v_x_1559_, 1);
if (lean_obj_tag(v_tail_1561_) == 0)
{
lean_object* v_head_1562_; 
lean_dec(v_sep_1558_);
v_head_1562_ = lean_ctor_get(v_x_1559_, 0);
lean_inc(v_head_1562_);
lean_dec_ref_known(v_x_1559_, 2);
return v_head_1562_;
}
else
{
lean_object* v_head_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_inc_ref(v_tail_1561_);
v_head_1563_ = lean_ctor_get(v_x_1559_, 0);
lean_inc(v_head_1563_);
lean_dec_ref_known(v_x_1559_, 2);
v___x_1564_ = lean_array_mk(v_sep_1558_);
v___x_1565_ = ((lean_object*)(l_List_setTR___redArg___closed__0));
v___x_1566_ = l___private_Init_Data_List_Impl_0__List_intercalateTR_go___redArg(v___x_1564_, v_head_1563_, v_tail_1561_, v___x_1565_);
lean_dec_ref(v___x_1564_);
return v___x_1566_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_intercalateTR(lean_object* v_00_u03b1_1567_, lean_object* v_sep_1568_, lean_object* v_x_1569_){
_start:
{
lean_object* v___x_1570_; 
v___x_1570_ = l_List_intercalateTR___redArg(v_sep_1568_, v_x_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_match__1_splitter___redArg(lean_object* v_x_1571_, lean_object* v_h__1_1572_, lean_object* v_h__2_1573_, lean_object* v_h__3_1574_){
_start:
{
if (lean_obj_tag(v_x_1571_) == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_dec(v_h__3_1574_);
lean_dec(v_h__2_1573_);
v___x_1575_ = lean_box(0);
v___x_1576_ = lean_apply_1(v_h__1_1572_, v___x_1575_);
return v___x_1576_;
}
else
{
lean_object* v_tail_1577_; 
lean_dec(v_h__1_1572_);
v_tail_1577_ = lean_ctor_get(v_x_1571_, 1);
if (lean_obj_tag(v_tail_1577_) == 0)
{
lean_object* v_head_1578_; lean_object* v___x_1579_; 
lean_dec(v_h__3_1574_);
v_head_1578_ = lean_ctor_get(v_x_1571_, 0);
lean_inc(v_head_1578_);
lean_dec_ref_known(v_x_1571_, 2);
v___x_1579_ = lean_apply_1(v_h__2_1573_, v_head_1578_);
return v___x_1579_;
}
else
{
lean_object* v_head_1580_; lean_object* v___x_1581_; 
lean_inc_ref(v_tail_1577_);
lean_dec(v_h__2_1573_);
v_head_1580_ = lean_ctor_get(v_x_1571_, 0);
lean_inc(v_head_1580_);
lean_dec_ref_known(v_x_1571_, 2);
v___x_1581_ = lean_apply_3(v_h__3_1574_, v_head_1580_, v_tail_1577_, lean_box(0));
return v___x_1581_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_match__1_splitter(lean_object* v_00_u03b1_1582_, lean_object* v_motive_1583_, lean_object* v_x_1584_, lean_object* v_h__1_1585_, lean_object* v_h__2_1586_, lean_object* v_h__3_1587_){
_start:
{
if (lean_obj_tag(v_x_1584_) == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
lean_dec(v_h__3_1587_);
lean_dec(v_h__2_1586_);
v___x_1588_ = lean_box(0);
v___x_1589_ = lean_apply_1(v_h__1_1585_, v___x_1588_);
return v___x_1589_;
}
else
{
lean_object* v_tail_1590_; 
lean_dec(v_h__1_1585_);
v_tail_1590_ = lean_ctor_get(v_x_1584_, 1);
if (lean_obj_tag(v_tail_1590_) == 0)
{
lean_object* v_head_1591_; lean_object* v___x_1592_; 
lean_dec(v_h__3_1587_);
v_head_1591_ = lean_ctor_get(v_x_1584_, 0);
lean_inc(v_head_1591_);
lean_dec_ref_known(v_x_1584_, 2);
v___x_1592_ = lean_apply_1(v_h__2_1586_, v_head_1591_);
return v___x_1592_;
}
else
{
lean_object* v_head_1593_; lean_object* v___x_1594_; 
lean_inc_ref(v_tail_1590_);
lean_dec(v_h__2_1586_);
v_head_1593_ = lean_ctor_get(v_x_1584_, 0);
lean_inc(v_head_1593_);
lean_dec_ref_known(v_x_1584_, 2);
v___x_1594_ = lean_apply_3(v_h__3_1587_, v_head_1593_, v_tail_1590_, lean_box(0));
return v___x_1594_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go_match__1_splitter___redArg(lean_object* v_x_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_, lean_object* v_h__1_1598_, lean_object* v_h__2_1599_){
_start:
{
if (lean_obj_tag(v_x_1596_) == 0)
{
lean_object* v___x_1600_; 
lean_dec(v_h__2_1599_);
v___x_1600_ = lean_apply_2(v_h__1_1598_, v_x_1595_, v_x_1597_);
return v___x_1600_;
}
else
{
lean_object* v_head_1601_; lean_object* v_tail_1602_; lean_object* v___x_1603_; 
lean_dec(v_h__1_1598_);
v_head_1601_ = lean_ctor_get(v_x_1596_, 0);
lean_inc(v_head_1601_);
v_tail_1602_ = lean_ctor_get(v_x_1596_, 1);
lean_inc(v_tail_1602_);
lean_dec_ref_known(v_x_1596_, 2);
v___x_1603_ = lean_apply_4(v_h__2_1599_, v_x_1595_, v_head_1601_, v_tail_1602_, v_x_1597_);
return v___x_1603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_intercalateTR_go_match__1_splitter(lean_object* v_00_u03b1_1604_, lean_object* v_motive_1605_, lean_object* v_x_1606_, lean_object* v_x_1607_, lean_object* v_x_1608_, lean_object* v_h__1_1609_, lean_object* v_h__2_1610_){
_start:
{
if (lean_obj_tag(v_x_1607_) == 0)
{
lean_object* v___x_1611_; 
lean_dec(v_h__2_1610_);
v___x_1611_ = lean_apply_2(v_h__1_1609_, v_x_1606_, v_x_1608_);
return v___x_1611_;
}
else
{
lean_object* v_head_1612_; lean_object* v_tail_1613_; lean_object* v___x_1614_; 
lean_dec(v_h__1_1609_);
v_head_1612_ = lean_ctor_get(v_x_1607_, 0);
lean_inc(v_head_1612_);
v_tail_1613_ = lean_ctor_get(v_x_1607_, 1);
lean_inc(v_tail_1613_);
lean_dec_ref_known(v_x_1607_, 2);
v___x_1614_ = lean_apply_4(v_h__2_1610_, v_x_1606_, v_head_1612_, v_tail_1613_, v_x_1608_);
return v___x_1614_;
}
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
