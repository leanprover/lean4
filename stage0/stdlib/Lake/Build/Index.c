// Lean compiler output
// Module: Lake.Build.Index
// Imports: public import Lake.Build.Fetch import Lake.Config.Monad import Lake.Build.Topological import Lake.Util.StoreInsts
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
uint8_t l_Lake_BuildKey_quickCmp(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lake_instDecidableEqBuildKey_decEq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_BuildInfo_key(lean_object*);
lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* l_Lake_BuildKey_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_FacetConfigMap_get_x3f(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lake_buildCycleError(lean_object*);
lean_object* l_instMonadFinallyBaseIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_BuildKey_quickCmp___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Std_Mutex_atomically___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildKey_quickCmp___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__0 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__0_value;
static const lean_closure_object l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadFinallyBaseIO___aux__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__1 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__0 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__0_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__1 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__1_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__2 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__2_value;
static lean_once_cell_t l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "invalid target '"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "': target not found in package"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__5 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__5_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "': input target is of kind '"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__6 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__6_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "', but facet expects '"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__7 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__7_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__8 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__8_value;
static const lean_string_object l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "': unknown facet '"};
static const lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__9 = (const lean_object*)&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recFetchWithIndex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recFetchWithIndex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_FetchT_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Index_0__Lake_recFetchWithIndex___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_FetchT_run___redArg___closed__0 = (const lean_object*)&l_Lake_FetchT_run___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_FetchT_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_FetchT_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_FetchT_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_FetchT_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0(lean_object* v_key_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_5_ = lean_st_ref_get(v_ref_3_);
v___x_6_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___closed__0));
v___x_7_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v___x_6_, v___x_5_, v_key_2_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___boxed(lean_object* v_key_8_, lean_object* v_ref_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0(v_key_8_, v_ref_9_);
lean_dec(v_ref_9_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1(lean_object* v_key_12_, lean_object* v_a_13_, lean_object* v_x_14_){
_start:
{
lean_object* v___x_16_; lean_object* v_fst_18_; lean_object* v_snd_19_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_16_ = lean_st_ref_take(v_x_14_);
v___x_21_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___closed__0));
lean_inc_ref(v_key_12_);
lean_inc(v___x_16_);
v___x_22_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v___x_21_, v___x_16_, v_key_12_);
if (!lean_is_scalar(v___x_22_))
{
lean_object* v_val_25_; 
lean_dec_ref(v_a_13_);
lean_dec_ref(v_key_12_);
v_val_25_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_val_25_);
lean_dec_ref_known(v___x_22_, 1);
v_fst_18_ = v_val_25_;
v_snd_19_ = v___x_16_;
goto v___jp_17_;
}
else
{
uint8_t v___x_23_; 
lean_inc(v___x_16_);
lean_inc_ref(v_key_12_);
v___x_23_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___x_21_, v_key_12_, v___x_16_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; 
lean_inc_ref(v_a_13_);
v___x_24_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_21_, v_key_12_, v_a_13_, v___x_16_);
v_fst_18_ = v_a_13_;
v_snd_19_ = v___x_24_;
goto v___jp_17_;
}
else
{
lean_dec_ref(v_key_12_);
v_fst_18_ = v_a_13_;
v_snd_19_ = v___x_16_;
goto v___jp_17_;
}
}
v___jp_17_:
{
lean_object* v___x_20_; 
v___x_20_ = lean_st_ref_put(v_x_14_, v_snd_19_);
return v_fst_18_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1___boxed(lean_object* v_key_26_, lean_object* v_a_27_, lean_object* v_x_28_, lean_object* v___y_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1(v_key_26_, v_a_27_, v_x_28_);
lean_dec(v_x_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27(lean_object* v_key_33_, lean_object* v_create_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v___f_42_; lean_object* v___x_43_; lean_object* v___f_44_; lean_object* v___x_45_; lean_object* v___x_6390__overap_46_; lean_object* v___x_47_; 
lean_inc_ref(v_key_33_);
v___f_42_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__0___boxed), 3, 1);
lean_closure_set(v___f_42_, 0, v_key_33_);
v___x_43_ = l_instMonadBaseIO;
v___f_44_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__0));
v___x_45_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___closed__1));
lean_inc_ref(v_a_38_);
v___x_6390__overap_46_ = l_Std_Mutex_atomically___redArg(v___x_43_, v___f_44_, v___x_45_, v_a_38_, v___f_42_);
v___x_47_ = lean_apply_1(v___x_6390__overap_46_, lean_box(0));
if (lean_obj_tag(v___x_47_) == 1)
{
lean_object* v_val_48_; lean_object* v___x_49_; 
lean_dec_ref(v_a_35_);
lean_dec_ref(v_create_34_);
lean_dec_ref(v_key_33_);
v_val_48_ = lean_ctor_get(v___x_47_, 0);
lean_inc(v_val_48_);
lean_dec_ref_known(v___x_47_, 1);
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v_val_48_);
lean_ctor_set(v___x_49_, 1, v_a_40_);
return v___x_49_;
}
else
{
lean_object* v___x_50_; 
lean_dec(v___x_47_);
lean_inc_ref(v_a_39_);
lean_inc_ref(v_a_38_);
lean_inc(v_a_37_);
lean_inc(v_a_36_);
v___x_50_ = lean_apply_7(v_create_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, lean_box(0));
if (lean_ptr_tag(v___x_50_) == 0)
{
lean_object* v_a_51_; lean_object* v_a_52_; lean_object* v___x_54_; uint8_t v_isShared_55_; uint8_t v_isSharedCheck_62_; 
v_a_51_ = lean_ctor_get(v___x_50_, 0);
v_a_52_ = lean_ctor_get(v___x_50_, 1);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_50_);
if (v_isSharedCheck_62_ == 0)
{
v___x_54_ = v___x_50_;
v_isShared_55_ = v_isSharedCheck_62_;
goto v_resetjp_53_;
}
else
{
lean_inc(v_a_52_);
lean_inc(v_a_51_);
lean_dec(v___x_50_);
v___x_54_ = lean_box(0);
v_isShared_55_ = v_isSharedCheck_62_;
goto v_resetjp_53_;
}
v_resetjp_53_:
{
lean_object* v___f_56_; lean_object* v___x_6395__overap_57_; lean_object* v___x_58_; lean_object* v___x_60_; 
v___f_56_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___lam__1___boxed), 4, 2);
lean_closure_set(v___f_56_, 0, v_key_33_);
lean_closure_set(v___f_56_, 1, v_a_51_);
lean_inc_ref(v_a_38_);
v___x_6395__overap_57_ = l_Std_Mutex_atomically___redArg(v___x_43_, v___f_44_, v___x_45_, v_a_38_, v___f_56_);
v___x_58_ = lean_apply_1(v___x_6395__overap_57_, lean_box(0));
if (v_isShared_55_ == 0)
{
lean_ctor_set(v___x_54_, 0, v___x_58_);
v___x_60_ = v___x_54_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v___x_58_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_a_52_);
v___x_60_ = v_reuseFailAlloc_61_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
return v___x_60_;
}
}
}
else
{
lean_dec_ref(v_key_33_);
return v___x_50_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27___boxed(lean_object* v_key_63_, lean_object* v_create_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Lake_Build_Index_0__Lake_fetchOrCreate_x27(v_key_63_, v_create_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
lean_dec(v_a_66_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(lean_object* v_mutex_73_, lean_object* v_k_74_){
_start:
{
lean_object* v_ref_76_; lean_object* v_mutex_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v_ref_76_ = lean_ctor_get(v_mutex_73_, 0);
lean_inc(v_ref_76_);
v_mutex_77_ = lean_ctor_get(v_mutex_73_, 1);
lean_inc(v_mutex_77_);
lean_dec_ref(v_mutex_73_);
v___x_78_ = lean_io_basemutex_lock(v_mutex_77_);
v___x_79_ = lean_apply_2(v_k_74_, v_ref_76_, lean_box(0));
v___x_80_ = lean_io_basemutex_unlock(v_mutex_77_);
lean_dec(v_mutex_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg___boxed(lean_object* v_mutex_81_, lean_object* v_k_82_, lean_object* v___y_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_mutex_81_, v_k_82_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1(lean_object* v_00_u03b1_85_, lean_object* v_00_u03b2_86_, lean_object* v_mutex_87_, lean_object* v_k_88_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_mutex_87_, v_k_88_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___boxed(lean_object* v_00_u03b1_91_, lean_object* v_00_u03b2_92_, lean_object* v_mutex_93_, lean_object* v_k_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1(v_00_u03b1_91_, v_00_u03b2_92_, v_mutex_93_, v_k_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(lean_object* v_t_97_, lean_object* v_k_98_){
_start:
{
if (!lean_is_scalar(v_t_97_))
{
lean_object* v_k_99_; lean_object* v_v_100_; lean_object* v_l_101_; lean_object* v_r_102_; uint8_t v___x_103_; 
v_k_99_ = lean_ctor_get(v_t_97_, 1);
v_v_100_ = lean_ctor_get(v_t_97_, 2);
v_l_101_ = lean_ctor_get(v_t_97_, 3);
v_r_102_ = lean_ctor_get(v_t_97_, 4);
v___x_103_ = l_Lake_BuildKey_quickCmp(v_k_98_, v_k_99_);
switch(v___x_103_)
{
case 0:
{
v_t_97_ = v_l_101_;
goto _start;
}
case 1:
{
lean_object* v___x_105_; 
lean_inc(v_v_100_);
v___x_105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_105_, 0, v_v_100_);
return v___x_105_;
}
case 2:
{
v_t_97_ = v_r_102_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_107_; 
v___x_107_ = lean_box(0);
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg___boxed(lean_object* v_t_108_, lean_object* v_k_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v_t_108_, v_k_109_);
lean_dec_ref(v_k_109_);
lean_dec(v_t_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0(lean_object* v_key_111_, lean_object* v_ref_112_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_st_ref_get(v_ref_112_);
v___x_115_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v___x_114_, v_key_111_);
lean_dec(v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0___boxed(lean_object* v_key_116_, lean_object* v_ref_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0(v_key_116_, v_ref_117_);
lean_dec(v_ref_117_);
lean_dec_ref(v_key_116_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(lean_object* v_k_120_, lean_object* v_v_121_, lean_object* v_t_122_){
_start:
{
if (!lean_is_scalar(v_t_122_))
{
lean_object* v_size_123_; lean_object* v_k_124_; lean_object* v_v_125_; lean_object* v_l_126_; lean_object* v_r_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_389_; 
v_size_123_ = lean_ctor_get(v_t_122_, 0);
v_k_124_ = lean_ctor_get(v_t_122_, 1);
v_v_125_ = lean_ctor_get(v_t_122_, 2);
v_l_126_ = lean_ctor_get(v_t_122_, 3);
v_r_127_ = lean_ctor_get(v_t_122_, 4);
v_isSharedCheck_389_ = !lean_is_exclusive(v_t_122_);
if (v_isSharedCheck_389_ == 0)
{
v___x_129_ = v_t_122_;
v_isShared_130_ = v_isSharedCheck_389_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_r_127_);
lean_inc(v_l_126_);
lean_inc(v_v_125_);
lean_inc(v_k_124_);
lean_inc(v_size_123_);
lean_dec(v_t_122_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_389_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
uint8_t v___x_131_; 
v___x_131_ = l_Lake_BuildKey_quickCmp(v_k_120_, v_k_124_);
switch(v___x_131_)
{
case 0:
{
lean_object* v_impl_132_; lean_object* v___x_133_; 
lean_dec(v_size_123_);
v_impl_132_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(v_k_120_, v_v_121_, v_l_126_);
v___x_133_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_127_))
{
lean_object* v_size_134_; lean_object* v_size_135_; lean_object* v_k_136_; lean_object* v_v_137_; lean_object* v_l_138_; lean_object* v_r_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v_size_134_ = lean_ctor_get(v_r_127_, 0);
v_size_135_ = lean_ctor_get(v_impl_132_, 0);
v_k_136_ = lean_ctor_get(v_impl_132_, 1);
v_v_137_ = lean_ctor_get(v_impl_132_, 2);
v_l_138_ = lean_ctor_get(v_impl_132_, 3);
v_r_139_ = lean_ctor_get(v_impl_132_, 4);
lean_inc(v_r_139_);
v___x_140_ = lean_unsigned_to_nat(3u);
v___x_141_ = lean_nat_mul(v___x_140_, v_size_134_);
v___x_142_ = lean_nat_dec_lt(v___x_141_, v_size_135_);
lean_dec(v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_146_; 
lean_dec(v_r_139_);
v___x_143_ = lean_nat_add(v___x_133_, v_size_135_);
v___x_144_ = lean_nat_add(v___x_143_, v_size_134_);
lean_dec(v___x_143_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 3, v_impl_132_);
lean_ctor_set(v___x_129_, 0, v___x_144_);
v___x_146_ = v___x_129_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_147_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_147_, 3, v_impl_132_);
lean_ctor_set(v_reuseFailAlloc_147_, 4, v_r_127_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
else
{
lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_204_; 
lean_inc(v_l_138_);
lean_inc(v_v_137_);
lean_inc(v_k_136_);
lean_inc(v_size_135_);
v_isSharedCheck_204_ = !lean_is_exclusive(v_impl_132_);
if (v_isSharedCheck_204_ == 0)
{
lean_object* v_unused_205_; lean_object* v_unused_206_; lean_object* v_unused_207_; lean_object* v_unused_208_; lean_object* v_unused_209_; 
v_unused_205_ = lean_ctor_get(v_impl_132_, 4);
lean_dec(v_unused_205_);
v_unused_206_ = lean_ctor_get(v_impl_132_, 3);
lean_dec(v_unused_206_);
v_unused_207_ = lean_ctor_get(v_impl_132_, 2);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_impl_132_, 1);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_impl_132_, 0);
lean_dec(v_unused_209_);
v___x_149_ = v_impl_132_;
v_isShared_150_ = v_isSharedCheck_204_;
goto v_resetjp_148_;
}
else
{
lean_dec(v_impl_132_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_204_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v_size_151_; lean_object* v_size_152_; lean_object* v_k_153_; lean_object* v_v_154_; lean_object* v_l_155_; lean_object* v_r_156_; lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v_size_151_ = lean_ctor_get(v_l_138_, 0);
v_size_152_ = lean_ctor_get(v_r_139_, 0);
v_k_153_ = lean_ctor_get(v_r_139_, 1);
v_v_154_ = lean_ctor_get(v_r_139_, 2);
v_l_155_ = lean_ctor_get(v_r_139_, 3);
v_r_156_ = lean_ctor_get(v_r_139_, 4);
v___x_157_ = lean_unsigned_to_nat(2u);
v___x_158_ = lean_nat_mul(v___x_157_, v_size_151_);
v___x_159_ = lean_nat_dec_lt(v_size_152_, v___x_158_);
lean_dec(v___x_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_188_; 
lean_inc(v_r_156_);
lean_inc(v_l_155_);
lean_inc(v_v_154_);
lean_inc(v_k_153_);
v_isSharedCheck_188_ = !lean_is_exclusive(v_r_139_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; lean_object* v_unused_190_; lean_object* v_unused_191_; lean_object* v_unused_192_; lean_object* v_unused_193_; 
v_unused_189_ = lean_ctor_get(v_r_139_, 4);
lean_dec(v_unused_189_);
v_unused_190_ = lean_ctor_get(v_r_139_, 3);
lean_dec(v_unused_190_);
v_unused_191_ = lean_ctor_get(v_r_139_, 2);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_r_139_, 1);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_r_139_, 0);
lean_dec(v_unused_193_);
v___x_161_ = v_r_139_;
v_isShared_162_ = v_isSharedCheck_188_;
goto v_resetjp_160_;
}
else
{
lean_dec(v_r_139_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_188_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v___y_168_; lean_object* v___x_176_; lean_object* v___y_178_; 
v___x_163_ = lean_nat_add(v___x_133_, v_size_135_);
lean_dec(v_size_135_);
v___x_164_ = lean_nat_add(v___x_163_, v_size_134_);
lean_dec(v___x_163_);
v___x_176_ = lean_nat_add(v___x_133_, v_size_151_);
if (!lean_is_scalar(v_l_155_))
{
lean_object* v_size_186_; 
v_size_186_ = lean_ctor_get(v_l_155_, 0);
lean_inc(v_size_186_);
v___y_178_ = v_size_186_;
goto v___jp_177_;
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_unsigned_to_nat(0u);
v___y_178_ = v___x_187_;
goto v___jp_177_;
}
v___jp_165_:
{
lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_169_ = lean_nat_add(v___y_167_, v___y_168_);
lean_dec(v___y_168_);
lean_dec(v___y_167_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 4, v_r_127_);
lean_ctor_set(v___x_161_, 3, v_r_156_);
lean_ctor_set(v___x_161_, 2, v_v_125_);
lean_ctor_set(v___x_161_, 1, v_k_124_);
lean_ctor_set(v___x_161_, 0, v___x_169_);
v___x_171_ = v___x_161_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_r_156_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v_r_127_);
v___x_171_ = v_reuseFailAlloc_175_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
lean_object* v___x_173_; 
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 4, v___x_171_);
lean_ctor_set(v___x_149_, 3, v___y_166_);
lean_ctor_set(v___x_149_, 2, v_v_154_);
lean_ctor_set(v___x_149_, 1, v_k_153_);
lean_ctor_set(v___x_149_, 0, v___x_164_);
v___x_173_ = v___x_149_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_k_153_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_v_154_);
lean_ctor_set(v_reuseFailAlloc_174_, 3, v___y_166_);
lean_ctor_set(v_reuseFailAlloc_174_, 4, v___x_171_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
v___jp_177_:
{
lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_179_ = lean_nat_add(v___x_176_, v___y_178_);
lean_dec(v___y_178_);
lean_dec(v___x_176_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_l_155_);
lean_ctor_set(v___x_129_, 3, v_l_138_);
lean_ctor_set(v___x_129_, 2, v_v_137_);
lean_ctor_set(v___x_129_, 1, v_k_136_);
lean_ctor_set(v___x_129_, 0, v___x_179_);
v___x_181_ = v___x_129_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_k_136_);
lean_ctor_set(v_reuseFailAlloc_185_, 2, v_v_137_);
lean_ctor_set(v_reuseFailAlloc_185_, 3, v_l_138_);
lean_ctor_set(v_reuseFailAlloc_185_, 4, v_l_155_);
v___x_181_ = v_reuseFailAlloc_185_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_182_; 
v___x_182_ = lean_nat_add(v___x_133_, v_size_134_);
if (!lean_is_scalar(v_r_156_))
{
lean_object* v_size_183_; 
v_size_183_ = lean_ctor_get(v_r_156_, 0);
lean_inc(v_size_183_);
v___y_166_ = v___x_181_;
v___y_167_ = v___x_182_;
v___y_168_ = v_size_183_;
goto v___jp_165_;
}
else
{
lean_object* v___x_184_; 
v___x_184_ = lean_unsigned_to_nat(0u);
v___y_166_ = v___x_181_;
v___y_167_ = v___x_182_;
v___y_168_ = v___x_184_;
goto v___jp_165_;
}
}
}
}
}
else
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_194_ = lean_nat_add(v___x_133_, v_size_135_);
lean_dec(v_size_135_);
v___x_195_ = lean_nat_add(v___x_194_, v_size_134_);
lean_dec(v___x_194_);
v___x_196_ = lean_nat_add(v___x_133_, v_size_134_);
v___x_197_ = lean_nat_add(v___x_196_, v_size_152_);
lean_dec(v___x_196_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 4, v_r_127_);
lean_ctor_set(v___x_149_, 3, v_r_139_);
lean_ctor_set(v___x_149_, 2, v_v_125_);
lean_ctor_set(v___x_149_, 1, v_k_124_);
lean_ctor_set(v___x_149_, 0, v___x_197_);
v___x_199_ = v___x_149_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_r_139_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_r_127_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v___x_199_);
lean_ctor_set(v___x_129_, 3, v_l_138_);
lean_ctor_set(v___x_129_, 2, v_v_137_);
lean_ctor_set(v___x_129_, 1, v_k_136_);
lean_ctor_set(v___x_129_, 0, v___x_195_);
v___x_201_ = v___x_129_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_k_136_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_v_137_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v_l_138_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
}
}
else
{
lean_object* v_l_210_; 
v_l_210_ = lean_ctor_get(v_impl_132_, 3);
if (!lean_is_scalar(v_l_210_))
{
lean_object* v_r_211_; lean_object* v_k_212_; lean_object* v_v_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_224_; 
lean_inc_ref(v_l_210_);
v_r_211_ = lean_ctor_get(v_impl_132_, 4);
v_k_212_ = lean_ctor_get(v_impl_132_, 1);
v_v_213_ = lean_ctor_get(v_impl_132_, 2);
v_isSharedCheck_224_ = !lean_is_exclusive(v_impl_132_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; lean_object* v_unused_226_; 
v_unused_225_ = lean_ctor_get(v_impl_132_, 3);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_impl_132_, 0);
lean_dec(v_unused_226_);
v___x_215_ = v_impl_132_;
v_isShared_216_ = v_isSharedCheck_224_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_r_211_);
lean_inc(v_v_213_);
lean_inc(v_k_212_);
lean_dec(v_impl_132_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_224_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_217_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_211_);
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 3, v_r_211_);
lean_ctor_set(v___x_215_, 2, v_v_125_);
lean_ctor_set(v___x_215_, 1, v_k_124_);
lean_ctor_set(v___x_215_, 0, v___x_133_);
v___x_219_ = v___x_215_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v_r_211_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v_r_211_);
v___x_219_ = v_reuseFailAlloc_223_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v___x_219_);
lean_ctor_set(v___x_129_, 3, v_l_210_);
lean_ctor_set(v___x_129_, 2, v_v_213_);
lean_ctor_set(v___x_129_, 1, v_k_212_);
lean_ctor_set(v___x_129_, 0, v___x_217_);
v___x_221_ = v___x_129_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_k_212_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_v_213_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v_l_210_);
lean_ctor_set(v_reuseFailAlloc_222_, 4, v___x_219_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
else
{
lean_object* v_r_227_; 
v_r_227_ = lean_ctor_get(v_impl_132_, 4);
lean_inc(v_r_227_);
if (!lean_is_scalar(v_r_227_))
{
lean_object* v_k_228_; lean_object* v_v_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_252_; 
lean_inc(v_l_210_);
v_k_228_ = lean_ctor_get(v_impl_132_, 1);
v_v_229_ = lean_ctor_get(v_impl_132_, 2);
v_isSharedCheck_252_ = !lean_is_exclusive(v_impl_132_);
if (v_isSharedCheck_252_ == 0)
{
lean_object* v_unused_253_; lean_object* v_unused_254_; lean_object* v_unused_255_; 
v_unused_253_ = lean_ctor_get(v_impl_132_, 4);
lean_dec(v_unused_253_);
v_unused_254_ = lean_ctor_get(v_impl_132_, 3);
lean_dec(v_unused_254_);
v_unused_255_ = lean_ctor_get(v_impl_132_, 0);
lean_dec(v_unused_255_);
v___x_231_ = v_impl_132_;
v_isShared_232_ = v_isSharedCheck_252_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_v_229_);
lean_inc(v_k_228_);
lean_dec(v_impl_132_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_252_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v_k_233_; lean_object* v_v_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_248_; 
v_k_233_ = lean_ctor_get(v_r_227_, 1);
v_v_234_ = lean_ctor_get(v_r_227_, 2);
v_isSharedCheck_248_ = !lean_is_exclusive(v_r_227_);
if (v_isSharedCheck_248_ == 0)
{
lean_object* v_unused_249_; lean_object* v_unused_250_; lean_object* v_unused_251_; 
v_unused_249_ = lean_ctor_get(v_r_227_, 4);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_r_227_, 3);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_r_227_, 0);
lean_dec(v_unused_251_);
v___x_236_ = v_r_227_;
v_isShared_237_ = v_isSharedCheck_248_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_v_234_);
lean_inc(v_k_233_);
lean_dec(v_r_227_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_248_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; lean_object* v___x_240_; 
v___x_238_ = lean_unsigned_to_nat(3u);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 4, v_l_210_);
lean_ctor_set(v___x_236_, 3, v_l_210_);
lean_ctor_set(v___x_236_, 2, v_v_229_);
lean_ctor_set(v___x_236_, 1, v_k_228_);
lean_ctor_set(v___x_236_, 0, v___x_133_);
v___x_240_ = v___x_236_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_k_228_);
lean_ctor_set(v_reuseFailAlloc_247_, 2, v_v_229_);
lean_ctor_set(v_reuseFailAlloc_247_, 3, v_l_210_);
lean_ctor_set(v_reuseFailAlloc_247_, 4, v_l_210_);
v___x_240_ = v_reuseFailAlloc_247_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_object* v___x_242_; 
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 4, v_l_210_);
lean_ctor_set(v___x_231_, 2, v_v_125_);
lean_ctor_set(v___x_231_, 1, v_k_124_);
lean_ctor_set(v___x_231_, 0, v___x_133_);
v___x_242_ = v___x_231_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_l_210_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_l_210_);
v___x_242_ = v_reuseFailAlloc_246_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
lean_object* v___x_244_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v___x_242_);
lean_ctor_set(v___x_129_, 3, v___x_240_);
lean_ctor_set(v___x_129_, 2, v_v_234_);
lean_ctor_set(v___x_129_, 1, v_k_233_);
lean_ctor_set(v___x_129_, 0, v___x_238_);
v___x_244_ = v___x_129_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_k_233_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_v_234_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_245_, 4, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
}
}
}
else
{
lean_object* v___x_256_; lean_object* v___x_258_; 
v___x_256_ = lean_unsigned_to_nat(2u);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_r_227_);
lean_ctor_set(v___x_129_, 3, v_impl_132_);
lean_ctor_set(v___x_129_, 0, v___x_256_);
v___x_258_ = v___x_129_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_impl_132_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_r_227_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
}
case 1:
{
lean_object* v___x_261_; 
lean_dec(v_v_125_);
lean_dec(v_k_124_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 2, v_v_121_);
lean_ctor_set(v___x_129_, 1, v_k_120_);
v___x_261_ = v___x_129_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_size_123_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_120_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_121_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v_l_126_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v_r_127_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
case 2:
{
lean_object* v_impl_263_; lean_object* v___x_264_; 
lean_dec(v_size_123_);
v_impl_263_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(v_k_120_, v_v_121_, v_r_127_);
v___x_264_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_126_))
{
lean_object* v_size_265_; lean_object* v_size_266_; lean_object* v_k_267_; lean_object* v_v_268_; lean_object* v_l_269_; lean_object* v_r_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v_size_265_ = lean_ctor_get(v_l_126_, 0);
v_size_266_ = lean_ctor_get(v_impl_263_, 0);
v_k_267_ = lean_ctor_get(v_impl_263_, 1);
v_v_268_ = lean_ctor_get(v_impl_263_, 2);
v_l_269_ = lean_ctor_get(v_impl_263_, 3);
lean_inc(v_l_269_);
v_r_270_ = lean_ctor_get(v_impl_263_, 4);
v___x_271_ = lean_unsigned_to_nat(3u);
v___x_272_ = lean_nat_mul(v___x_271_, v_size_265_);
v___x_273_ = lean_nat_dec_lt(v___x_272_, v_size_266_);
lean_dec(v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_277_; 
lean_dec(v_l_269_);
v___x_274_ = lean_nat_add(v___x_264_, v_size_265_);
v___x_275_ = lean_nat_add(v___x_274_, v_size_266_);
lean_dec(v___x_274_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_impl_263_);
lean_ctor_set(v___x_129_, 0, v___x_275_);
v___x_277_ = v___x_129_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_275_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_278_, 3, v_l_126_);
lean_ctor_set(v_reuseFailAlloc_278_, 4, v_impl_263_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
else
{
lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_333_; 
lean_inc(v_r_270_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
lean_inc(v_size_266_);
v_isSharedCheck_333_ = !lean_is_exclusive(v_impl_263_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; lean_object* v_unused_337_; lean_object* v_unused_338_; 
v_unused_334_ = lean_ctor_get(v_impl_263_, 4);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_impl_263_, 3);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_impl_263_, 2);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_impl_263_, 1);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_impl_263_, 0);
lean_dec(v_unused_338_);
v___x_280_ = v_impl_263_;
v_isShared_281_ = v_isSharedCheck_333_;
goto v_resetjp_279_;
}
else
{
lean_dec(v_impl_263_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_333_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v_size_282_; lean_object* v_k_283_; lean_object* v_v_284_; lean_object* v_l_285_; lean_object* v_r_286_; lean_object* v_size_287_; lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v_size_282_ = lean_ctor_get(v_l_269_, 0);
v_k_283_ = lean_ctor_get(v_l_269_, 1);
v_v_284_ = lean_ctor_get(v_l_269_, 2);
v_l_285_ = lean_ctor_get(v_l_269_, 3);
v_r_286_ = lean_ctor_get(v_l_269_, 4);
v_size_287_ = lean_ctor_get(v_r_270_, 0);
v___x_288_ = lean_unsigned_to_nat(2u);
v___x_289_ = lean_nat_mul(v___x_288_, v_size_287_);
v___x_290_ = lean_nat_dec_lt(v_size_282_, v___x_289_);
lean_dec(v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_318_; 
lean_inc(v_r_286_);
lean_inc(v_l_285_);
lean_inc(v_v_284_);
lean_inc(v_k_283_);
v_isSharedCheck_318_ = !lean_is_exclusive(v_l_269_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; lean_object* v_unused_320_; lean_object* v_unused_321_; lean_object* v_unused_322_; lean_object* v_unused_323_; 
v_unused_319_ = lean_ctor_get(v_l_269_, 4);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_l_269_, 3);
lean_dec(v_unused_320_);
v_unused_321_ = lean_ctor_get(v_l_269_, 2);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v_l_269_, 1);
lean_dec(v_unused_322_);
v_unused_323_ = lean_ctor_get(v_l_269_, 0);
lean_dec(v_unused_323_);
v___x_292_ = v_l_269_;
v_isShared_293_ = v_isSharedCheck_318_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_l_269_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_318_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v___y_299_; lean_object* v___y_308_; 
v___x_294_ = lean_nat_add(v___x_264_, v_size_265_);
v___x_295_ = lean_nat_add(v___x_294_, v_size_266_);
lean_dec(v_size_266_);
if (!lean_is_scalar(v_l_285_))
{
lean_object* v_size_316_; 
v_size_316_ = lean_ctor_get(v_l_285_, 0);
lean_inc(v_size_316_);
v___y_308_ = v_size_316_;
goto v___jp_307_;
}
else
{
lean_object* v___x_317_; 
v___x_317_ = lean_unsigned_to_nat(0u);
v___y_308_ = v___x_317_;
goto v___jp_307_;
}
v___jp_296_:
{
lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_300_ = lean_nat_add(v___y_297_, v___y_299_);
lean_dec(v___y_299_);
lean_dec(v___y_297_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 4, v_r_270_);
lean_ctor_set(v___x_292_, 3, v_r_286_);
lean_ctor_set(v___x_292_, 2, v_v_268_);
lean_ctor_set(v___x_292_, 1, v_k_267_);
lean_ctor_set(v___x_292_, 0, v___x_300_);
v___x_302_ = v___x_292_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v_r_286_);
lean_ctor_set(v_reuseFailAlloc_306_, 4, v_r_270_);
v___x_302_ = v_reuseFailAlloc_306_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_304_; 
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 4, v___x_302_);
lean_ctor_set(v___x_280_, 3, v___y_298_);
lean_ctor_set(v___x_280_, 2, v_v_284_);
lean_ctor_set(v___x_280_, 1, v_k_283_);
lean_ctor_set(v___x_280_, 0, v___x_295_);
v___x_304_ = v___x_280_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_k_283_);
lean_ctor_set(v_reuseFailAlloc_305_, 2, v_v_284_);
lean_ctor_set(v_reuseFailAlloc_305_, 3, v___y_298_);
lean_ctor_set(v_reuseFailAlloc_305_, 4, v___x_302_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
v___jp_307_:
{
lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_309_ = lean_nat_add(v___x_294_, v___y_308_);
lean_dec(v___y_308_);
lean_dec(v___x_294_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_l_285_);
lean_ctor_set(v___x_129_, 0, v___x_309_);
v___x_311_ = v___x_129_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v_l_126_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v_l_285_);
v___x_311_ = v_reuseFailAlloc_315_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; 
v___x_312_ = lean_nat_add(v___x_264_, v_size_287_);
if (!lean_is_scalar(v_r_286_))
{
lean_object* v_size_313_; 
v_size_313_ = lean_ctor_get(v_r_286_, 0);
lean_inc(v_size_313_);
v___y_297_ = v___x_312_;
v___y_298_ = v___x_311_;
v___y_299_ = v_size_313_;
goto v___jp_296_;
}
else
{
lean_object* v___x_314_; 
v___x_314_ = lean_unsigned_to_nat(0u);
v___y_297_ = v___x_312_;
v___y_298_ = v___x_311_;
v___y_299_ = v___x_314_;
goto v___jp_296_;
}
}
}
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_324_ = lean_nat_add(v___x_264_, v_size_265_);
v___x_325_ = lean_nat_add(v___x_324_, v_size_266_);
lean_dec(v_size_266_);
v___x_326_ = lean_nat_add(v___x_324_, v_size_282_);
lean_dec(v___x_324_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 4, v_l_269_);
lean_ctor_set(v___x_280_, 3, v_l_126_);
lean_ctor_set(v___x_280_, 2, v_v_125_);
lean_ctor_set(v___x_280_, 1, v_k_124_);
lean_ctor_set(v___x_280_, 0, v___x_326_);
v___x_328_ = v___x_280_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_326_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_332_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_332_, 3, v_l_126_);
lean_ctor_set(v_reuseFailAlloc_332_, 4, v_l_269_);
v___x_328_ = v_reuseFailAlloc_332_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_330_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_r_270_);
lean_ctor_set(v___x_129_, 3, v___x_328_);
lean_ctor_set(v___x_129_, 2, v_v_268_);
lean_ctor_set(v___x_129_, 1, v_k_267_);
lean_ctor_set(v___x_129_, 0, v___x_325_);
v___x_330_ = v___x_129_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_331_, 3, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_331_, 4, v_r_270_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
}
}
}
}
else
{
lean_object* v_l_339_; 
v_l_339_ = lean_ctor_get(v_impl_263_, 3);
lean_inc(v_l_339_);
if (!lean_is_scalar(v_l_339_))
{
lean_object* v_r_340_; lean_object* v_k_341_; lean_object* v_v_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_365_; 
v_r_340_ = lean_ctor_get(v_impl_263_, 4);
v_k_341_ = lean_ctor_get(v_impl_263_, 1);
v_v_342_ = lean_ctor_get(v_impl_263_, 2);
v_isSharedCheck_365_ = !lean_is_exclusive(v_impl_263_);
if (v_isSharedCheck_365_ == 0)
{
lean_object* v_unused_366_; lean_object* v_unused_367_; 
v_unused_366_ = lean_ctor_get(v_impl_263_, 3);
lean_dec(v_unused_366_);
v_unused_367_ = lean_ctor_get(v_impl_263_, 0);
lean_dec(v_unused_367_);
v___x_344_ = v_impl_263_;
v_isShared_345_ = v_isSharedCheck_365_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_r_340_);
lean_inc(v_v_342_);
lean_inc(v_k_341_);
lean_dec(v_impl_263_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_365_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v_k_346_; lean_object* v_v_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_361_; 
v_k_346_ = lean_ctor_get(v_l_339_, 1);
v_v_347_ = lean_ctor_get(v_l_339_, 2);
v_isSharedCheck_361_ = !lean_is_exclusive(v_l_339_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; lean_object* v_unused_363_; lean_object* v_unused_364_; 
v_unused_362_ = lean_ctor_get(v_l_339_, 4);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_l_339_, 3);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_l_339_, 0);
lean_dec(v_unused_364_);
v___x_349_ = v_l_339_;
v_isShared_350_ = v_isSharedCheck_361_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_v_347_);
lean_inc(v_k_346_);
lean_dec(v_l_339_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_361_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_340_, 2);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 4, v_r_340_);
lean_ctor_set(v___x_349_, 3, v_r_340_);
lean_ctor_set(v___x_349_, 2, v_v_125_);
lean_ctor_set(v___x_349_, 1, v_k_124_);
lean_ctor_set(v___x_349_, 0, v___x_264_);
v___x_353_ = v___x_349_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v_r_340_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v_r_340_);
v___x_353_ = v_reuseFailAlloc_360_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_355_; 
lean_inc(v_r_340_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 3, v_r_340_);
lean_ctor_set(v___x_344_, 0, v___x_264_);
v___x_355_ = v___x_344_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_k_341_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_v_342_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_r_340_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_r_340_);
v___x_355_ = v_reuseFailAlloc_359_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_357_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v___x_355_);
lean_ctor_set(v___x_129_, 3, v___x_353_);
lean_ctor_set(v___x_129_, 2, v_v_347_);
lean_ctor_set(v___x_129_, 1, v_k_346_);
lean_ctor_set(v___x_129_, 0, v___x_351_);
v___x_357_ = v___x_129_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_k_346_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_v_347_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v___x_355_);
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
}
else
{
lean_object* v_r_368_; 
v_r_368_ = lean_ctor_get(v_impl_263_, 4);
lean_inc(v_r_368_);
if (!lean_is_scalar(v_r_368_))
{
lean_object* v_k_369_; lean_object* v_v_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_381_; 
v_k_369_ = lean_ctor_get(v_impl_263_, 1);
v_v_370_ = lean_ctor_get(v_impl_263_, 2);
v_isSharedCheck_381_ = !lean_is_exclusive(v_impl_263_);
if (v_isSharedCheck_381_ == 0)
{
lean_object* v_unused_382_; lean_object* v_unused_383_; lean_object* v_unused_384_; 
v_unused_382_ = lean_ctor_get(v_impl_263_, 4);
lean_dec(v_unused_382_);
v_unused_383_ = lean_ctor_get(v_impl_263_, 3);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_impl_263_, 0);
lean_dec(v_unused_384_);
v___x_372_ = v_impl_263_;
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_v_370_);
lean_inc(v_k_369_);
lean_dec(v_impl_263_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_374_ = lean_unsigned_to_nat(3u);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 4, v_l_339_);
lean_ctor_set(v___x_372_, 2, v_v_125_);
lean_ctor_set(v___x_372_, 1, v_k_124_);
lean_ctor_set(v___x_372_, 0, v___x_264_);
v___x_376_ = v___x_372_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v_l_339_);
lean_ctor_set(v_reuseFailAlloc_380_, 4, v_l_339_);
v___x_376_ = v_reuseFailAlloc_380_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v___x_378_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_r_368_);
lean_ctor_set(v___x_129_, 3, v___x_376_);
lean_ctor_set(v___x_129_, 2, v_v_370_);
lean_ctor_set(v___x_129_, 1, v_k_369_);
lean_ctor_set(v___x_129_, 0, v___x_374_);
v___x_378_ = v___x_129_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v_k_369_);
lean_ctor_set(v_reuseFailAlloc_379_, 2, v_v_370_);
lean_ctor_set(v_reuseFailAlloc_379_, 3, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_379_, 4, v_r_368_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
}
}
else
{
lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_385_ = lean_unsigned_to_nat(2u);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_impl_263_);
lean_ctor_set(v___x_129_, 3, v_r_368_);
lean_ctor_set(v___x_129_, 0, v___x_385_);
v___x_387_ = v___x_129_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_r_368_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v_impl_263_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_390_ = lean_unsigned_to_nat(1u);
v___x_391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
lean_ctor_set(v___x_391_, 1, v_k_120_);
lean_ctor_set(v___x_391_, 2, v_v_121_);
lean_ctor_set(v___x_391_, 3, v_t_122_);
lean_ctor_set(v___x_391_, 4, v_t_122_);
return v___x_391_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(lean_object* v_k_392_, lean_object* v_t_393_){
_start:
{
if (!lean_is_scalar(v_t_393_))
{
lean_object* v_k_394_; lean_object* v_l_395_; lean_object* v_r_396_; uint8_t v___x_397_; 
v_k_394_ = lean_ctor_get(v_t_393_, 1);
v_l_395_ = lean_ctor_get(v_t_393_, 3);
v_r_396_ = lean_ctor_get(v_t_393_, 4);
v___x_397_ = l_Lake_BuildKey_quickCmp(v_k_392_, v_k_394_);
switch(v___x_397_)
{
case 0:
{
v_t_393_ = v_l_395_;
goto _start;
}
case 1:
{
uint8_t v___x_399_; 
v___x_399_ = 1;
return v___x_399_;
}
case 2:
{
v_t_393_ = v_r_396_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_401_; 
v___x_401_ = 0;
return v___x_401_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg___boxed(lean_object* v_k_402_, lean_object* v_t_403_){
_start:
{
uint8_t v_res_404_; lean_object* v_r_405_; 
v_res_404_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(v_k_402_, v_t_403_);
lean_dec(v_t_403_);
lean_dec_ref(v_k_402_);
v_r_405_ = lean_box(v_res_404_);
return v_r_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1(lean_object* v_key_406_, lean_object* v_a_407_, lean_object* v_x_408_){
_start:
{
lean_object* v___x_410_; lean_object* v_fst_412_; lean_object* v_snd_413_; lean_object* v___x_415_; 
v___x_410_ = lean_st_ref_take(v_x_408_);
v___x_415_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v___x_410_, v_key_406_);
if (!lean_is_scalar(v___x_415_))
{
lean_object* v_val_418_; 
lean_dec_ref(v_a_407_);
lean_dec_ref(v_key_406_);
v_val_418_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v___x_415_, 1);
v_fst_412_ = v_val_418_;
v_snd_413_ = v___x_410_;
goto v___jp_411_;
}
else
{
uint8_t v___x_416_; 
v___x_416_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(v_key_406_, v___x_410_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; 
lean_inc_ref(v_a_407_);
v___x_417_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(v_key_406_, v_a_407_, v___x_410_);
v_fst_412_ = v_a_407_;
v_snd_413_ = v___x_417_;
goto v___jp_411_;
}
else
{
lean_dec_ref(v_key_406_);
v_fst_412_ = v_a_407_;
v_snd_413_ = v___x_410_;
goto v___jp_411_;
}
}
v___jp_411_:
{
lean_object* v___x_414_; 
v___x_414_ = lean_st_ref_put(v_x_408_, v_snd_413_);
return v_fst_412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1___boxed(lean_object* v_key_419_, lean_object* v_a_420_, lean_object* v_x_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1(v_key_419_, v_a_420_, v_x_421_);
lean_dec(v_x_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2(lean_object* v___x_424_, lean_object* v_ref_425_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_st_ref_get(v_ref_425_);
v___x_428_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v___x_427_, v___x_424_);
lean_dec(v___x_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2___boxed(lean_object* v___x_429_, lean_object* v_ref_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2(v___x_429_, v_ref_430_);
lean_dec(v_ref_430_);
lean_dec_ref(v___x_429_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3(lean_object* v___x_433_, lean_object* v_a_434_, lean_object* v_x_435_){
_start:
{
lean_object* v___x_437_; lean_object* v_fst_439_; lean_object* v_snd_440_; lean_object* v___x_442_; 
v___x_437_ = lean_st_ref_take(v_x_435_);
v___x_442_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v___x_437_, v___x_433_);
if (!lean_is_scalar(v___x_442_))
{
lean_object* v_val_445_; 
lean_dec_ref(v_a_434_);
lean_dec_ref(v___x_433_);
v_val_445_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___x_442_, 1);
v_fst_439_ = v_val_445_;
v_snd_440_ = v___x_437_;
goto v___jp_438_;
}
else
{
uint8_t v___x_443_; 
v___x_443_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(v___x_433_, v___x_437_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; 
lean_inc_ref(v_a_434_);
v___x_444_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(v___x_433_, v_a_434_, v___x_437_);
v_fst_439_ = v_a_434_;
v_snd_440_ = v___x_444_;
goto v___jp_438_;
}
else
{
lean_dec_ref(v___x_433_);
v_fst_439_ = v_a_434_;
v_snd_440_ = v___x_437_;
goto v___jp_438_;
}
}
v___jp_438_:
{
lean_object* v___x_441_; 
v___x_441_ = lean_st_ref_put(v_x_435_, v_snd_440_);
return v_fst_439_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3___boxed(lean_object* v___x_446_, lean_object* v_a_447_, lean_object* v_x_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3(v___x_446_, v_a_447_, v_x_448_);
lean_dec(v_x_448_);
return v_res_450_;
}
}
static lean_object* _init_l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3(void){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__2));
v___x_456_ = l_Lake_BuildTrace_nil(v___x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex(lean_object* v_info_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
if (lean_ptr_tag(v_info_463_) == 0)
{
lean_object* v_package_471_; lean_object* v_target_472_; lean_object* v___x_473_; 
v_package_471_ = lean_ctor_get(v_info_463_, 0);
v_target_472_ = lean_ctor_get(v_info_463_, 1);
v___x_473_ = l_Lake_Package_findTargetDecl_x3f(v_target_472_, v_package_471_);
if (lean_obj_tag(v___x_473_) == 1)
{
lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_523_; 
lean_inc(v_target_472_);
lean_inc_ref(v_package_471_);
v_isSharedCheck_523_ = !lean_is_exclusive(v_info_463_);
if (v_isSharedCheck_523_ == 0)
{
lean_object* v_unused_524_; lean_object* v_unused_525_; 
v_unused_524_ = lean_ctor_get(v_info_463_, 1);
lean_dec(v_unused_524_);
v_unused_525_ = lean_ctor_get(v_info_463_, 0);
lean_dec(v_unused_525_);
v___x_475_ = v_info_463_;
v_isShared_476_ = v_isSharedCheck_523_;
goto v_resetjp_474_;
}
else
{
lean_dec(v_info_463_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_523_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v_val_477_; lean_object* v_name_478_; lean_object* v_kind_479_; lean_object* v_config_480_; uint8_t v___x_481_; 
v_val_477_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_val_477_);
lean_dec_ref_known(v___x_473_, 1);
v_name_478_ = lean_ctor_get(v_val_477_, 1);
lean_inc(v_name_478_);
v_kind_479_ = lean_ctor_get(v_val_477_, 2);
lean_inc(v_kind_479_);
v_config_480_ = lean_ctor_get(v_val_477_, 3);
lean_inc(v_config_480_);
lean_dec(v_val_477_);
v___x_481_ = l_Lean_Name_isAnonymous(v_kind_479_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_490_; 
lean_dec(v_target_472_);
lean_dec_ref(v_a_464_);
v___x_482_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_482_, 0, v_package_471_);
lean_ctor_set(v___x_482_, 1, v_name_478_);
lean_ctor_set(v___x_482_, 2, v_config_480_);
v___x_483_ = lean_unsigned_to_nat(0u);
v___x_484_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__0));
v___x_485_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__1));
v___x_486_ = 0;
v___x_487_ = lean_obj_once(&l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3, &l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3_once, _init_l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__3);
v___x_488_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_488_, 0, v___x_484_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
lean_ctor_set(v___x_488_, 2, v___x_483_);
lean_ctor_set_uint8(v___x_488_, sizeof(void*)*3, v___x_486_);
lean_ctor_set_uint8(v___x_488_, sizeof(void*)*3 + 1, v___x_481_);
lean_ctor_set_uint8(v___x_488_, sizeof(void*)*3 + 2, v___x_481_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v___x_488_);
lean_ctor_set(v___x_475_, 0, v___x_482_);
v___x_490_ = v___x_475_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_482_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v___x_488_);
v___x_490_ = v_reuseFailAlloc_494_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_491_; lean_object* v_job_492_; lean_object* v___x_493_; 
v___x_491_ = lean_task_pure(v___x_490_);
v_job_492_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_job_492_, 0, v___x_491_);
lean_ctor_set(v_job_492_, 1, v_kind_479_);
lean_ctor_set(v_job_492_, 2, v___x_485_);
lean_ctor_set_uint8(v_job_492_, sizeof(void*)*3, v___x_481_);
v___x_493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_493_, 0, v_job_492_);
lean_ctor_set(v___x_493_, 1, v_a_469_);
return v___x_493_;
}
}
else
{
lean_object* v_keyName_495_; lean_object* v_fetchFn_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_521_; 
lean_dec(v_kind_479_);
lean_dec(v_name_478_);
v_keyName_495_ = lean_ctor_get(v_package_471_, 2);
v_fetchFn_496_ = lean_ctor_get(v_config_480_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v_config_480_);
if (v_isSharedCheck_521_ == 0)
{
lean_object* v_unused_522_; 
v_unused_522_ = lean_ctor_get(v_config_480_, 1);
lean_dec(v_unused_522_);
v___x_498_ = v_config_480_;
v_isShared_499_ = v_isSharedCheck_521_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_fetchFn_496_);
lean_dec(v_config_480_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_521_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v_key_501_; 
lean_inc(v_keyName_495_);
if (v_isShared_499_ == 0)
{
lean_ctor_set_tag(v___x_498_, 3);
lean_ctor_set(v___x_498_, 1, v_target_472_);
lean_ctor_set(v___x_498_, 0, v_keyName_495_);
v_key_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_keyName_495_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_target_472_);
v_key_501_ = v_reuseFailAlloc_520_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
lean_object* v___f_502_; lean_object* v___x_503_; 
lean_inc_ref(v_key_501_);
v___f_502_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__0___boxed), 3, 1);
lean_closure_set(v___f_502_, 0, v_key_501_);
lean_inc_ref(v_a_467_);
v___x_503_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_a_467_, v___f_502_);
if (lean_obj_tag(v___x_503_) == 1)
{
lean_object* v_val_504_; lean_object* v___x_506_; 
lean_dec_ref(v_key_501_);
lean_dec_ref(v_fetchFn_496_);
lean_dec_ref(v_package_471_);
lean_dec_ref(v_a_464_);
v_val_504_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_val_504_);
lean_dec_ref_known(v___x_503_, 1);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v_a_469_);
lean_ctor_set(v___x_475_, 0, v_val_504_);
v___x_506_ = v___x_475_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_val_504_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_a_469_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
else
{
lean_object* v___x_508_; 
lean_dec(v___x_503_);
lean_del_object(v___x_475_);
lean_inc_ref(v_a_468_);
lean_inc_ref(v_a_467_);
lean_inc(v_a_466_);
lean_inc(v_a_465_);
v___x_508_ = lean_apply_8(v_fetchFn_496_, v_package_471_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
if (lean_ptr_tag(v___x_508_) == 0)
{
lean_object* v_a_509_; lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_519_; 
v_a_509_ = lean_ctor_get(v___x_508_, 0);
v_a_510_ = lean_ctor_get(v___x_508_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_508_);
if (v_isSharedCheck_519_ == 0)
{
v___x_512_ = v___x_508_;
v_isShared_513_ = v_isSharedCheck_519_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_inc(v_a_509_);
lean_dec(v___x_508_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_519_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___f_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
v___f_514_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__1___boxed), 4, 2);
lean_closure_set(v___f_514_, 0, v_key_501_);
lean_closure_set(v___f_514_, 1, v_a_509_);
lean_inc_ref(v_a_467_);
v___x_515_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_a_467_, v___f_514_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_515_);
v___x_517_ = v___x_512_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_a_510_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
else
{
lean_dec_ref(v_key_501_);
return v___x_508_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
lean_dec(v___x_473_);
lean_dec_ref(v_a_464_);
v___x_526_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4));
v___x_527_ = l_Lake_BuildInfo_key(v_info_463_);
v___x_528_ = l_Lake_BuildKey_toString(v___x_527_);
v___x_529_ = lean_string_append(v___x_526_, v___x_528_);
lean_dec_ref(v___x_528_);
v___x_530_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__5));
v___x_531_ = lean_string_append(v___x_529_, v___x_530_);
v___x_532_ = 3;
v___x_533_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_533_, 0, v___x_531_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*1, v___x_532_);
v___x_534_ = lean_array_get_size(v_a_469_);
v___x_535_ = lean_array_push(v_a_469_, v___x_533_);
v___x_536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_534_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
return v___x_536_;
}
}
else
{
lean_object* v_toContext_537_; lean_object* v_target_538_; lean_object* v_kind_539_; lean_object* v_data_540_; lean_object* v_facet_541_; lean_object* v_facetConfigs_542_; lean_object* v___x_543_; 
v_toContext_537_ = lean_ctor_get(v_a_468_, 1);
v_target_538_ = lean_ctor_get(v_info_463_, 0);
v_kind_539_ = lean_ctor_get(v_info_463_, 1);
v_data_540_ = lean_ctor_get(v_info_463_, 2);
v_facet_541_ = lean_ctor_get(v_info_463_, 3);
v_facetConfigs_542_ = lean_ctor_get(v_toContext_537_, 6);
v___x_543_ = l_Lake_FacetConfigMap_get_x3f(v_facet_541_, v_facetConfigs_542_);
if (lean_obj_tag(v___x_543_) == 1)
{
lean_object* v_val_544_; lean_object* v_kind_545_; lean_object* v_fetchFn_546_; uint8_t v_memoize_547_; uint8_t v___x_548_; 
lean_inc(v_kind_539_);
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec_ref_known(v___x_543_, 1);
v_kind_545_ = lean_ctor_get(v_val_544_, 0);
lean_inc(v_kind_545_);
v_fetchFn_546_ = lean_ctor_get(v_val_544_, 1);
lean_inc_ref(v_fetchFn_546_);
v_memoize_547_ = lean_ctor_get_uint8(v_val_544_, sizeof(void*)*4 + 1);
lean_dec(v_val_544_);
v___x_548_ = lean_name_eq(v_kind_545_, v_kind_539_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
lean_dec_ref(v_fetchFn_546_);
lean_dec_ref(v_a_464_);
v___x_549_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4));
v___x_550_ = l_Lake_BuildInfo_key(v_info_463_);
v___x_551_ = l_Lake_BuildKey_toString(v___x_550_);
v___x_552_ = lean_string_append(v___x_549_, v___x_551_);
lean_dec_ref(v___x_551_);
v___x_553_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__6));
v___x_554_ = lean_string_append(v___x_552_, v___x_553_);
v___x_555_ = 1;
v___x_556_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_539_, v___x_555_);
v___x_557_ = lean_string_append(v___x_554_, v___x_556_);
lean_dec_ref(v___x_556_);
v___x_558_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__7));
v___x_559_ = lean_string_append(v___x_557_, v___x_558_);
v___x_560_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_545_, v___x_555_);
v___x_561_ = lean_string_append(v___x_559_, v___x_560_);
lean_dec_ref(v___x_560_);
v___x_562_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__8));
v___x_563_ = lean_string_append(v___x_561_, v___x_562_);
v___x_564_ = 3;
v___x_565_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_565_, 0, v___x_563_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*1, v___x_564_);
v___x_566_ = lean_array_get_size(v_a_469_);
v___x_567_ = lean_array_push(v_a_469_, v___x_565_);
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_566_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
return v___x_568_;
}
else
{
lean_inc(v_facet_541_);
lean_inc(v_data_540_);
lean_inc_ref(v_target_538_);
lean_dec(v_kind_545_);
lean_dec(v_kind_539_);
lean_dec_ref_known(v_info_463_, 4);
if (v_memoize_547_ == 0)
{
lean_object* v___x_569_; 
lean_dec(v_facet_541_);
lean_dec_ref(v_target_538_);
lean_inc_ref(v_a_468_);
lean_inc_ref(v_a_467_);
lean_inc(v_a_466_);
lean_inc(v_a_465_);
v___x_569_ = lean_apply_8(v_fetchFn_546_, v_data_540_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
return v___x_569_;
}
else
{
lean_object* v___x_570_; lean_object* v___f_571_; lean_object* v___x_572_; 
v___x_570_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_570_, 0, v_target_538_);
lean_ctor_set(v___x_570_, 1, v_facet_541_);
lean_inc_ref(v___x_570_);
v___f_571_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__2___boxed), 3, 1);
lean_closure_set(v___f_571_, 0, v___x_570_);
lean_inc_ref(v_a_467_);
v___x_572_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_a_467_, v___f_571_);
if (lean_obj_tag(v___x_572_) == 1)
{
lean_object* v_val_573_; lean_object* v___x_574_; 
lean_dec_ref_known(v___x_570_, 2);
lean_dec_ref(v_fetchFn_546_);
lean_dec(v_data_540_);
lean_dec_ref(v_a_464_);
v_val_573_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_val_573_);
lean_dec_ref_known(v___x_572_, 1);
v___x_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_574_, 0, v_val_573_);
lean_ctor_set(v___x_574_, 1, v_a_469_);
return v___x_574_;
}
else
{
lean_object* v___x_575_; 
lean_dec(v___x_572_);
lean_inc_ref(v_a_468_);
lean_inc_ref(v_a_467_);
lean_inc(v_a_466_);
lean_inc(v_a_465_);
v___x_575_ = lean_apply_8(v_fetchFn_546_, v_data_540_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, lean_box(0));
if (lean_ptr_tag(v___x_575_) == 0)
{
lean_object* v_a_576_; lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_586_; 
v_a_576_ = lean_ctor_get(v___x_575_, 0);
v_a_577_ = lean_ctor_get(v___x_575_, 1);
v_isSharedCheck_586_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_586_ == 0)
{
v___x_579_ = v___x_575_;
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_inc(v_a_576_);
lean_dec(v___x_575_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
v___f_581_ = lean_alloc_closure((void*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___lam__3___boxed), 4, 2);
lean_closure_set(v___f_581_, 0, v___x_570_);
lean_closure_set(v___f_581_, 1, v_a_576_);
lean_inc_ref(v_a_467_);
v___x_582_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__1___redArg(v_a_467_, v___f_581_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 0, v___x_582_);
v___x_584_ = v___x_579_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_a_577_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
else
{
lean_dec_ref_known(v___x_570_, 2);
return v___x_575_;
}
}
}
}
}
else
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
lean_inc(v_facet_541_);
lean_dec(v___x_543_);
lean_dec_ref(v_a_464_);
v___x_587_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__4));
v___x_588_ = l_Lake_BuildInfo_key(v_info_463_);
v___x_589_ = l_Lake_BuildKey_toString(v___x_588_);
v___x_590_ = lean_string_append(v___x_587_, v___x_589_);
lean_dec_ref(v___x_589_);
v___x_591_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__9));
v___x_592_ = lean_string_append(v___x_590_, v___x_591_);
v___x_593_ = 1;
v___x_594_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_facet_541_, v___x_593_);
v___x_595_ = lean_string_append(v___x_592_, v___x_594_);
lean_dec_ref(v___x_594_);
v___x_596_ = ((lean_object*)(l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___closed__8));
v___x_597_ = lean_string_append(v___x_595_, v___x_596_);
v___x_598_ = 3;
v___x_599_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_599_, 0, v___x_597_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*1, v___x_598_);
v___x_600_ = lean_array_get_size(v_a_469_);
v___x_601_ = lean_array_push(v_a_469_, v___x_599_);
v___x_602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_600_);
lean_ctor_set(v___x_602_, 1, v___x_601_);
return v___x_602_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recBuildWithIndex___boxed(lean_object* v_info_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex(v_info_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec_ref(v_a_607_);
lean_dec(v_a_606_);
lean_dec(v_a_605_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0(lean_object* v_00_u03b2_612_, lean_object* v_inst_613_, lean_object* v_t_614_, lean_object* v_k_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___redArg(v_t_614_, v_k_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0___boxed(lean_object* v_00_u03b2_617_, lean_object* v_inst_618_, lean_object* v_t_619_, lean_object* v_k_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__0(v_00_u03b2_617_, v_inst_618_, v_t_619_, v_k_620_);
lean_dec_ref(v_k_620_);
lean_dec(v_t_619_);
return v_res_621_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2(lean_object* v_00_u03b2_622_, lean_object* v_k_623_, lean_object* v_t_624_){
_start:
{
uint8_t v___x_625_; 
v___x_625_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___redArg(v_k_623_, v_t_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2___boxed(lean_object* v_00_u03b2_626_, lean_object* v_k_627_, lean_object* v_t_628_){
_start:
{
uint8_t v_res_629_; lean_object* v_r_630_; 
v_res_629_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__2(v_00_u03b2_626_, v_k_627_, v_t_628_);
lean_dec(v_t_628_);
lean_dec_ref(v_k_627_);
v_r_630_ = lean_box(v_res_629_);
return v_r_630_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3(lean_object* v_00_u03b2_631_, lean_object* v_k_632_, lean_object* v_v_633_, lean_object* v_t_634_, lean_object* v_hl_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Index_0__Lake_recBuildWithIndex_spec__3___redArg(v_k_632_, v_v_633_, v_t_634_);
return v___x_636_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0(lean_object* v_a_637_, lean_object* v_x_638_){
_start:
{
if (!lean_is_scalar(v_x_638_))
{
lean_object* v_head_640_; lean_object* v_tail_641_; uint8_t v___x_642_; 
v_head_640_ = lean_ctor_get(v_x_638_, 0);
v_tail_641_ = lean_ctor_get(v_x_638_, 1);
v___x_642_ = l_Lake_instDecidableEqBuildKey_decEq(v_a_637_, v_head_640_);
if (v___x_642_ == 0)
{
v_x_638_ = v_tail_641_;
goto _start;
}
else
{
return v___x_642_;
}
}
else
{
uint8_t v___x_639_; 
v___x_639_ = 0;
return v___x_639_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0___boxed(lean_object* v_a_644_, lean_object* v_x_645_){
_start:
{
uint8_t v_res_646_; lean_object* v_r_647_; 
v_res_646_ = l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0(v_a_644_, v_x_645_);
lean_dec(v_x_645_);
lean_dec_ref(v_a_644_);
v_r_647_ = lean_box(v_res_646_);
return v_r_647_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1(lean_object* v___x_648_, uint8_t v___x_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
if (!lean_is_scalar(v_a_650_))
{
lean_object* v_head_663_; lean_object* v_tail_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_686_; 
v_head_663_ = lean_ctor_get(v_a_650_, 0);
v_tail_664_ = lean_ctor_get(v_a_650_, 1);
v_isSharedCheck_686_ = !lean_is_exclusive(v_a_650_);
if (v_isSharedCheck_686_ == 0)
{
v___x_666_ = v_a_650_;
v_isShared_667_ = v_isSharedCheck_686_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_tail_664_);
lean_inc(v_head_663_);
lean_dec(v_a_650_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_686_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v_fst_668_; lean_object* v_snd_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_685_; 
v_fst_668_ = lean_ctor_get(v_a_651_, 0);
v_snd_669_ = lean_ctor_get(v_a_651_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v_a_651_);
if (v_isSharedCheck_685_ == 0)
{
v___x_671_ = v_a_651_;
v_isShared_672_ = v_isSharedCheck_685_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_snd_669_);
lean_inc(v_fst_668_);
lean_dec(v_a_651_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_685_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
uint8_t v___x_681_; 
v___x_681_ = l_Lake_instDecidableEqBuildKey_decEq(v_head_663_, v___x_648_);
if (v___x_681_ == 0)
{
if (v___x_649_ == 0)
{
goto v___jp_673_;
}
else
{
lean_object* v___x_682_; lean_object* v___x_683_; 
lean_del_object(v___x_671_);
lean_del_object(v___x_666_);
v___x_682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_682_, 0, v_head_663_);
lean_ctor_set(v___x_682_, 1, v_fst_668_);
v___x_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
lean_ctor_set(v___x_683_, 1, v_snd_669_);
v_a_650_ = v_tail_664_;
v_a_651_ = v___x_683_;
goto _start;
}
}
else
{
goto v___jp_673_;
}
v___jp_673_:
{
lean_object* v___x_675_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 1, v_snd_669_);
v___x_675_ = v___x_666_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_head_663_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_snd_669_);
v___x_675_ = v_reuseFailAlloc_680_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
lean_object* v___x_677_; 
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v___x_675_);
v___x_677_ = v___x_671_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_fst_668_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v___x_675_);
v___x_677_ = v_reuseFailAlloc_679_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
v_a_650_ = v_tail_664_;
v_a_651_ = v___x_677_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_fst_652_; lean_object* v_snd_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_662_; 
v_fst_652_ = lean_ctor_get(v_a_651_, 0);
v_snd_653_ = lean_ctor_get(v_a_651_, 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v_a_651_);
if (v_isSharedCheck_662_ == 0)
{
v___x_655_ = v_a_651_;
v_isShared_656_ = v_isSharedCheck_662_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_snd_653_);
lean_inc(v_fst_652_);
lean_dec(v_a_651_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_662_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_657_ = l_List_reverse___redArg(v_fst_652_);
v___x_658_ = l_List_reverse___redArg(v_snd_653_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v___x_658_);
lean_ctor_set(v___x_655_, 0, v___x_657_);
v___x_660_ = v___x_655_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v___x_658_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1___boxed(lean_object* v___x_687_, lean_object* v___x_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
uint8_t v___x_2335__boxed_691_; lean_object* v_res_692_; 
v___x_2335__boxed_691_ = lean_unbox(v___x_688_);
v_res_692_ = l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1(v___x_687_, v___x_2335__boxed_691_, v_a_689_, v_a_690_);
lean_dec_ref(v___x_687_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0___boxed(lean_object* v___x_693_, lean_object* v_a_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0(v___x_693_, v_a_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec(v___y_695_);
lean_dec(v___x_693_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(lean_object* v_a_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
lean_object* v___x_711_; uint8_t v___x_712_; 
lean_inc_ref(v_a_704_);
v___x_711_ = l_Lake_BuildInfo_key(v_a_704_);
v___x_712_ = l_List_elem___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__0(v___x_711_, v___y_706_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; lean_object* v___f_714_; lean_object* v___x_715_; 
lean_inc(v___y_706_);
v___x_713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_711_);
lean_ctor_set(v___x_713_, 1, v___y_706_);
lean_inc_ref(v___x_713_);
v___f_714_ = lean_alloc_closure((void*)(l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_714_, 0, v___x_713_);
v___x_715_ = l___private_Lake_Build_Index_0__Lake_recBuildWithIndex(v_a_704_, v___f_714_, v___y_705_, v___x_713_, v___y_707_, v___y_708_, v___y_709_);
lean_dec_ref_known(v___x_713_, 2);
return v___x_715_;
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v_fst_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_734_; 
lean_dec_ref(v_a_704_);
v___x_716_ = lean_box(0);
v___x_717_ = ((lean_object*)(l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___closed__0));
lean_inc(v___y_706_);
v___x_718_ = l_List_partition_loop___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__1(v___x_711_, v___x_712_, v___y_706_, v___x_717_);
v_fst_719_ = lean_ctor_get(v___x_718_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_718_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; 
v_unused_735_ = lean_ctor_get(v___x_718_, 1);
lean_dec(v_unused_735_);
v___x_721_ = v___x_718_;
v_isShared_722_ = v_isSharedCheck_734_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_fst_719_);
lean_dec(v___x_718_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_734_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_724_; 
lean_inc_ref(v___x_711_);
if (v_isShared_722_ == 0)
{
lean_ctor_set_tag(v___x_721_, 1);
lean_ctor_set(v___x_721_, 1, v_fst_719_);
lean_ctor_set(v___x_721_, 0, v___x_711_);
v___x_724_ = v___x_721_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_fst_719_);
v___x_724_ = v_reuseFailAlloc_733_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_711_);
lean_ctor_set(v___x_725_, 1, v___x_716_);
v___x_726_ = l_List_appendTR___redArg(v___x_724_, v___x_725_);
v___x_727_ = l_Lake_buildCycleError(v___x_726_);
v___x_728_ = 3;
v___x_729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_729_, 0, v___x_727_);
lean_ctor_set_uint8(v___x_729_, sizeof(void*)*1, v___x_728_);
v___x_730_ = lean_array_get_size(v___y_709_);
v___x_731_ = lean_array_push(v___y_709_, v___x_729_);
v___x_732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_730_);
lean_ctor_set(v___x_732_, 1, v___x_731_);
return v___x_732_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___lam__0(lean_object* v___x_736_, lean_object* v_a_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(v_a_737_, v___y_738_, v___x_736_, v___y_740_, v___y_741_, v___y_742_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg___boxed(lean_object* v_a_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(v_a_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec(v___y_746_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recFetchWithIndex(lean_object* v_info_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(v_info_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Index_0__Lake_recFetchWithIndex___boxed(lean_object* v_info_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l___private_Lake_Build_Index_0__Lake_recFetchWithIndex(v_info_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec(v_a_762_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0(lean_object* v_a_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(v_a_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0___boxed(lean_object* v_a_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0(v_a_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec(v___y_778_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2(lean_object* v_inst_785_, lean_object* v_a_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___redArg(v_a_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2___boxed(lean_object* v_inst_794_, lean_object* v_a_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l_Lake_recFetch___at___00Lake_recFetchAcyclic___at___00__private_Lake_Build_Index_0__Lake_recFetchWithIndex_spec__0_spec__2(v_inst_794_, v_a_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
lean_dec_ref(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec(v___y_796_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Lake_FetchT_run___redArg(lean_object* v_x_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = ((lean_object*)(l_Lake_FetchT_run___redArg___closed__0));
lean_inc_ref(v_a_808_);
lean_inc_ref(v_a_807_);
lean_inc(v_a_806_);
lean_inc(v_a_805_);
v___x_810_ = lean_apply_5(v_x_804_, v___x_809_, v_a_805_, v_a_806_, v_a_807_, v_a_808_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_Lake_FetchT_run___redArg___boxed(lean_object* v_x_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_Lake_FetchT_run___redArg(v_x_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_);
lean_dec_ref(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec(v_a_813_);
lean_dec(v_a_812_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lake_FetchT_run(lean_object* v_m_817_, lean_object* v_00_u03b1_818_, lean_object* v_x_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = ((lean_object*)(l_Lake_FetchT_run___redArg___closed__0));
lean_inc_ref(v_a_823_);
lean_inc_ref(v_a_822_);
lean_inc(v_a_821_);
lean_inc(v_a_820_);
v___x_825_ = lean_apply_5(v_x_819_, v___x_824_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lake_FetchT_run___boxed(lean_object* v_m_826_, lean_object* v_00_u03b1_827_, lean_object* v_x_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Lake_FetchT_run(v_m_826_, v_00_u03b1_827_, v_x_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
lean_dec_ref(v_a_832_);
lean_dec_ref(v_a_831_);
lean_dec(v_a_830_);
lean_dec(v_a_829_);
return v_res_833_;
}
}
lean_object* runtime_initialize_Lake_Build_Fetch(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Topological(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_StoreInsts(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Index(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Build_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Topological(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_StoreInsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Index(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Build_Fetch(uint8_t builtin);
lean_object* initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Topological(uint8_t builtin);
lean_object* initialize_Lake_Util_StoreInsts(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Index(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Build_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Topological(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_StoreInsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Index(builtin);
}
#ifdef __cplusplus
}
#endif
