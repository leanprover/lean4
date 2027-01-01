// Lean compiler output
// Module: Lean.Util.CollectAxioms
// Imports: public import Lean.MonadEnv import Lean.OriginalConstKind public import Lean.CoreM import Lean.Util.LakePath import Lean.Util.Path import Lean.Data.Json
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_KVMap_instValueBool;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_instToString___lam__0(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_environment_find(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_getOriginalConstKind_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_Lean_Elab_inServer;
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_searchPathRef;
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_determineLakePath();
lean_object* l_Lean_instToJsonImport_toJson(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqImport_beq(lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_instFromJsonImport_fromJson(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
static const lean_array_object l_Lean_instInhabitedCollectedAxioms_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedCollectedAxioms_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedCollectedAxioms_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedCollectedAxioms_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedCollectedAxioms_default = (const lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedCollectedAxioms = (const lean_object*)&l_Lean_instInhabitedCollectedAxioms_default___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Util.CollectAxioms"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "collectAndGet: '"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "' not in seen after collect"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(lean_object*);
static const lean_string_object l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "imports"};
static const lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0_value;
static const lean_string_object l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "searchPath"};
static const lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1 = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1_value;
static const lean_string_object l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "consts"};
static const lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2 = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2_value;
static const lean_array_object l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3 = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson(lean_object*);
static const lean_closure_object l_Lean_CollectAxioms_instToJsonRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_CollectAxioms_instToJsonRequest_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_CollectAxioms_instToJsonRequest___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_CollectAxioms_instToJsonRequest = (const lean_object*)&l_Lean_CollectAxioms_instToJsonRequest___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__0_value;
static const lean_string_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "CollectAxioms"};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__1 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__1_value;
static const lean_string_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Request"};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__2 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__2_value;
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value_aux_0),((lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(129, 175, 141, 9, 38, 74, 177, 0)}};
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value_aux_1),((lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(9, 16, 187, 9, 92, 196, 146, 173)}};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4;
static const lean_string_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6;
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 36, 215, 236, 248, 74, 62, 169)}};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9;
static const lean_string_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11;
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(184, 203, 244, 55, 27, 161, 192, 176)}};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15;
static const lean_ctor_object l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 37, 237, 71, 143, 42, 43, 26)}};
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16_value;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18;
static lean_once_cell_t l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19;
LEAN_EXPORT struct lean_results_1 l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_CollectAxioms_instFromJsonRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_CollectAxioms_instFromJsonRequest_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_CollectAxioms_instFromJsonRequest___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_CollectAxioms_instFromJsonRequest = (const lean_object*)&l_Lean_CollectAxioms_instFromJsonRequest___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_CollectAxioms_handleRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CollectAxioms_handleRequest___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_handleRequest___closed__0_value;
static const lean_ctor_object l_Lean_CollectAxioms_handleRequest___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_CollectAxioms_handleRequest___boxed__const__1 = (const lean_object*)&l_Lean_CollectAxioms_handleRequest___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_CollectAxioms_handleRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4___boxed(lean_object*);
static const lean_array_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "`lake collect-axioms` returned an unexpected number of results"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__1 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__1_value;
static const lean_ctor_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__1_value)}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2_value;
static const lean_ctor_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "collect-axioms"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "--no-build"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "--no-cache"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6_value;
static lean_once_cell_t l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7;
static const lean_array_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "`lake collect-axioms` failed:\n"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "\nUse `lake check` to check the axioms used by the project instead."};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "imports are out of date and must be rebuilt"};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13_value;
static const lean_string_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "; use the \"Restart File\" command in your editor."};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14 = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instInhabitedOnUnresolved_default;
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instInhabitedOnUnresolved;
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instBEqOnUnresolved_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_CollectAxioms_instBEqOnUnresolved___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_CollectAxioms_instBEqOnUnresolved_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved___closed__0 = (const lean_object*)&l_Lean_CollectAxioms_instBEqOnUnresolved___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved = (const lean_object*)&l_Lean_CollectAxioms_instBEqOnUnresolved___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_collectAxioms___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "failed to collect the axioms of imported declarations: "};
static const lean_object* l_Lean_collectAxioms___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_collectAxioms___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__8(lean_object*, lean_object*);
static const lean_string_object l_Lean_collectAxioms___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "cannot collect the axioms of '"};
static const lean_object* l_Lean_collectAxioms___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__9___closed__0_value;
static const lean_string_object l_Lean_collectAxioms___redArg___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "': it depends on imported declarations whose bodies are not loaded, "};
static const lean_object* l_Lean_collectAxioms___redArg___lam__9___closed__1 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__9___closed__1_value;
static const lean_string_object l_Lean_collectAxioms___redArg___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 149, .m_capacity = 149, .m_length = 148, .m_data = ". Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out."};
static const lean_object* l_Lean_collectAxioms___redArg___lam__9___closed__2 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__9___closed__2_value;
static const lean_string_object l_Lean_collectAxioms___redArg___lam__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " and "};
static const lean_object* l_Lean_collectAxioms___redArg___lam__9___closed__3 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__9___closed__3_value;
static const lean_string_object l_Lean_collectAxioms___redArg___lam__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " more"};
static const lean_object* l_Lean_collectAxioms___redArg___lam__9___closed__4 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__9___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_collectAxioms___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__0_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_collectAxioms___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__1 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__1_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_insert, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__2 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__2_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_collectAxioms___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__3 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__3_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__4 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_7_ = lean_unsigned_to_nat(0u);
v___x_8_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_9_ = l_Lean_NameSet_empty;
v___x_10_ = lean_box(1);
v___x_11_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_9_);
lean_ctor_set(v___x_11_, 2, v___x_9_);
lean_ctor_set(v___x_11_, 3, v___x_10_);
lean_ctor_set(v___x_11_, 4, v___x_8_);
lean_ctor_set(v___x_11_, 5, v___x_7_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(lean_object* v_env_12_, lean_object* v_x_13_, uint8_t v_localOnly_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v_fst_18_; 
v___x_15_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_15_, 0, v_env_12_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*1, v_localOnly_14_);
v___x_16_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0);
v___x_17_ = lean_apply_2(v_x_13_, v___x_15_, v___x_16_);
v_fst_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_fst_18_);
lean_dec_ref(v___x_17_);
return v_fst_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___boxed(lean_object* v_env_19_, lean_object* v_x_20_, lean_object* v_localOnly_21_){
_start:
{
uint8_t v_localOnly_boxed_22_; lean_object* v_res_23_; 
v_localOnly_boxed_22_ = lean_unbox(v_localOnly_21_);
v_res_23_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_19_, v_x_20_, v_localOnly_boxed_22_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM(lean_object* v_00_u03b1_24_, lean_object* v_env_25_, lean_object* v_x_26_, uint8_t v_localOnly_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_25_, v_x_26_, v_localOnly_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___boxed(lean_object* v_00_u03b1_29_, lean_object* v_env_30_, lean_object* v_x_31_, lean_object* v_localOnly_32_){
_start:
{
uint8_t v_localOnly_boxed_33_; lean_object* v_res_34_; 
v_localOnly_boxed_33_ = lean_unbox(v_localOnly_32_);
v_res_34_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM(v_00_u03b1_29_, v_env_30_, v_x_31_, v_localOnly_boxed_33_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(lean_object* v_as_35_, size_t v_i_36_, size_t v_stop_37_, lean_object* v_b_38_){
_start:
{
uint8_t v___x_39_; 
v___x_39_ = lean_usize_dec_eq(v_i_36_, v_stop_37_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; lean_object* v___x_41_; size_t v___x_42_; size_t v___x_43_; 
v___x_40_ = lean_array_uget_borrowed(v_as_35_, v_i_36_);
lean_inc(v___x_40_);
v___x_41_ = l_Lean_NameSet_insert(v_b_38_, v___x_40_);
v___x_42_ = ((size_t)1ULL);
v___x_43_ = lean_usize_add(v_i_36_, v___x_42_);
v_i_36_ = v___x_43_;
v_b_38_ = v___x_41_;
goto _start;
}
else
{
return v_b_38_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0___boxed(lean_object* v_as_45_, lean_object* v_i_46_, lean_object* v_stop_47_, lean_object* v_b_48_){
_start:
{
size_t v_i_boxed_49_; size_t v_stop_boxed_50_; lean_object* v_res_51_; 
v_i_boxed_49_ = lean_unbox_usize(v_i_46_);
lean_dec(v_i_46_);
v_stop_boxed_50_ = lean_unbox_usize(v_stop_47_);
lean_dec(v_stop_47_);
v_res_51_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(v_as_45_, v_i_boxed_49_, v_stop_boxed_50_, v_b_48_);
lean_dec_ref(v_as_45_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(lean_object* v_s_52_, lean_object* v_axs_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = lean_array_get_size(v_axs_53_);
v___x_56_ = lean_nat_dec_lt(v___x_54_, v___x_55_);
if (v___x_56_ == 0)
{
return v_s_52_;
}
else
{
size_t v___x_57_; size_t v___x_58_; lean_object* v___x_59_; 
v___x_57_ = ((size_t)0ULL);
v___x_58_ = lean_usize_of_nat(v___x_55_);
v___x_59_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(v_axs_53_, v___x_57_, v___x_58_, v_s_52_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray___boxed(lean_object* v_s_60_, lean_object* v_axs_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_s_60_, v_axs_61_);
lean_dec_ref(v_axs_61_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(lean_object* v___x_63_, lean_object* v_as_64_, size_t v_i_65_, size_t v_stop_66_, lean_object* v_b_67_){
_start:
{
uint8_t v___x_68_; 
v___x_68_ = lean_usize_dec_eq(v_i_65_, v_stop_66_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; size_t v___x_71_; size_t v___x_72_; 
v___x_69_ = lean_array_uget_borrowed(v_as_64_, v_i_65_);
lean_inc_ref(v___x_63_);
lean_inc(v___x_69_);
v___x_70_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_69_, v___x_63_, v_b_67_);
v___x_71_ = ((size_t)1ULL);
v___x_72_ = lean_usize_add(v_i_65_, v___x_71_);
v_i_65_ = v___x_72_;
v_b_67_ = v___x_70_;
goto _start;
}
else
{
lean_dec_ref(v___x_63_);
return v_b_67_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4___boxed(lean_object* v___x_74_, lean_object* v_as_75_, lean_object* v_i_76_, lean_object* v_stop_77_, lean_object* v_b_78_){
_start:
{
size_t v_i_boxed_79_; size_t v_stop_boxed_80_; lean_object* v_res_81_; 
v_i_boxed_79_ = lean_unbox_usize(v_i_76_);
lean_dec(v_i_76_);
v_stop_boxed_80_ = lean_unbox_usize(v_stop_77_);
lean_dec(v_stop_77_);
v_res_81_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(v___x_74_, v_as_75_, v_i_boxed_79_, v_stop_boxed_80_, v_b_78_);
lean_dec_ref(v_as_75_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(lean_object* v_k_82_, lean_object* v_t_83_){
_start:
{
if (!lean_is_scalar(v_t_83_))
{
lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_714_; 
v_k_84_ = lean_ctor_get(v_t_83_, 1);
v_v_85_ = lean_ctor_get(v_t_83_, 2);
v_l_86_ = lean_ctor_get(v_t_83_, 3);
v_r_87_ = lean_ctor_get(v_t_83_, 4);
v_isSharedCheck_714_ = !lean_is_exclusive(v_t_83_);
if (v_isSharedCheck_714_ == 0)
{
lean_object* v_unused_715_; 
v_unused_715_ = lean_ctor_get(v_t_83_, 0);
lean_dec(v_unused_715_);
v___x_89_ = v_t_83_;
v_isShared_90_ = v_isSharedCheck_714_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_r_87_);
lean_inc(v_l_86_);
lean_inc(v_v_85_);
lean_inc(v_k_84_);
lean_dec(v_t_83_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_714_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
uint8_t v___x_91_; 
v___x_91_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_82_, v_k_84_);
switch(v___x_91_)
{
case 0:
{
lean_object* v_impl_92_; lean_object* v___x_93_; 
v_impl_92_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_82_, v_l_86_);
v___x_93_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_92_))
{
if (!lean_is_scalar(v_r_87_))
{
lean_object* v_size_94_; lean_object* v_size_95_; lean_object* v_k_96_; lean_object* v_v_97_; lean_object* v_l_98_; lean_object* v_r_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v_size_94_ = lean_ctor_get(v_impl_92_, 0);
v_size_95_ = lean_ctor_get(v_r_87_, 0);
v_k_96_ = lean_ctor_get(v_r_87_, 1);
v_v_97_ = lean_ctor_get(v_r_87_, 2);
v_l_98_ = lean_ctor_get(v_r_87_, 3);
lean_inc(v_l_98_);
v_r_99_ = lean_ctor_get(v_r_87_, 4);
v___x_100_ = lean_unsigned_to_nat(3u);
v___x_101_ = lean_nat_mul(v___x_100_, v_size_94_);
v___x_102_ = lean_nat_dec_lt(v___x_101_, v_size_95_);
lean_dec(v___x_101_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_106_; 
lean_dec(v_l_98_);
v___x_103_ = lean_nat_add(v___x_93_, v_size_94_);
v___x_104_ = lean_nat_add(v___x_103_, v_size_95_);
lean_dec(v___x_103_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 3, v_impl_92_);
lean_ctor_set(v___x_89_, 0, v___x_104_);
v___x_106_ = v___x_89_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_107_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_107_, 4, v_r_87_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
else
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_162_; 
lean_inc(v_r_99_);
lean_inc(v_v_97_);
lean_inc(v_k_96_);
lean_inc(v_size_95_);
v_isSharedCheck_162_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_162_ == 0)
{
lean_object* v_unused_163_; lean_object* v_unused_164_; lean_object* v_unused_165_; lean_object* v_unused_166_; lean_object* v_unused_167_; 
v_unused_163_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_163_);
v_unused_164_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_164_);
v_unused_165_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_166_);
v_unused_167_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_167_);
v___x_109_ = v_r_87_;
v_isShared_110_ = v_isSharedCheck_162_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_r_87_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_162_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_size_111_; lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v_l_114_; lean_object* v_r_115_; lean_object* v_size_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v_size_111_ = lean_ctor_get(v_l_98_, 0);
v_k_112_ = lean_ctor_get(v_l_98_, 1);
v_v_113_ = lean_ctor_get(v_l_98_, 2);
v_l_114_ = lean_ctor_get(v_l_98_, 3);
v_r_115_ = lean_ctor_get(v_l_98_, 4);
v_size_116_ = lean_ctor_get(v_r_99_, 0);
v___x_117_ = lean_unsigned_to_nat(2u);
v___x_118_ = lean_nat_mul(v___x_117_, v_size_116_);
v___x_119_ = lean_nat_dec_lt(v_size_111_, v___x_118_);
lean_dec(v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_147_; 
lean_inc(v_r_115_);
lean_inc(v_l_114_);
lean_inc(v_v_113_);
lean_inc(v_k_112_);
v_isSharedCheck_147_ = !lean_is_exclusive(v_l_98_);
if (v_isSharedCheck_147_ == 0)
{
lean_object* v_unused_148_; lean_object* v_unused_149_; lean_object* v_unused_150_; lean_object* v_unused_151_; lean_object* v_unused_152_; 
v_unused_148_ = lean_ctor_get(v_l_98_, 4);
lean_dec(v_unused_148_);
v_unused_149_ = lean_ctor_get(v_l_98_, 3);
lean_dec(v_unused_149_);
v_unused_150_ = lean_ctor_get(v_l_98_, 2);
lean_dec(v_unused_150_);
v_unused_151_ = lean_ctor_get(v_l_98_, 1);
lean_dec(v_unused_151_);
v_unused_152_ = lean_ctor_get(v_l_98_, 0);
lean_dec(v_unused_152_);
v___x_121_ = v_l_98_;
v_isShared_122_ = v_isSharedCheck_147_;
goto v_resetjp_120_;
}
else
{
lean_dec(v_l_98_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_147_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___y_126_; lean_object* v___y_127_; lean_object* v___y_128_; lean_object* v___y_137_; 
v___x_123_ = lean_nat_add(v___x_93_, v_size_94_);
v___x_124_ = lean_nat_add(v___x_123_, v_size_95_);
lean_dec(v_size_95_);
if (!lean_is_scalar(v_l_114_))
{
lean_object* v_size_145_; 
v_size_145_ = lean_ctor_get(v_l_114_, 0);
lean_inc(v_size_145_);
v___y_137_ = v_size_145_;
goto v___jp_136_;
}
else
{
lean_object* v___x_146_; 
v___x_146_ = lean_unsigned_to_nat(0u);
v___y_137_ = v___x_146_;
goto v___jp_136_;
}
v___jp_125_:
{
lean_object* v___x_129_; lean_object* v___x_131_; 
v___x_129_ = lean_nat_add(v___y_126_, v___y_128_);
lean_dec(v___y_128_);
lean_dec(v___y_126_);
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 4, v_r_99_);
lean_ctor_set(v___x_121_, 3, v_r_115_);
lean_ctor_set(v___x_121_, 2, v_v_97_);
lean_ctor_set(v___x_121_, 1, v_k_96_);
lean_ctor_set(v___x_121_, 0, v___x_129_);
v___x_131_ = v___x_121_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_k_96_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_v_97_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v_r_115_);
lean_ctor_set(v_reuseFailAlloc_135_, 4, v_r_99_);
v___x_131_ = v_reuseFailAlloc_135_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v___x_131_);
lean_ctor_set(v___x_109_, 3, v___y_127_);
lean_ctor_set(v___x_109_, 2, v_v_113_);
lean_ctor_set(v___x_109_, 1, v_k_112_);
lean_ctor_set(v___x_109_, 0, v___x_124_);
v___x_133_ = v___x_109_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_112_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_113_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v___y_127_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
v___jp_136_:
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_nat_add(v___x_123_, v___y_137_);
lean_dec(v___y_137_);
lean_dec(v___x_123_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_114_);
lean_ctor_set(v___x_89_, 3, v_impl_92_);
lean_ctor_set(v___x_89_, 0, v___x_138_);
v___x_140_ = v___x_89_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_144_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_144_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_144_, 4, v_l_114_);
v___x_140_ = v_reuseFailAlloc_144_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; 
v___x_141_ = lean_nat_add(v___x_93_, v_size_116_);
if (!lean_is_scalar(v_r_115_))
{
lean_object* v_size_142_; 
v_size_142_ = lean_ctor_get(v_r_115_, 0);
lean_inc(v_size_142_);
v___y_126_ = v___x_141_;
v___y_127_ = v___x_140_;
v___y_128_ = v_size_142_;
goto v___jp_125_;
}
else
{
lean_object* v___x_143_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___y_126_ = v___x_141_;
v___y_127_ = v___x_140_;
v___y_128_ = v___x_143_;
goto v___jp_125_;
}
}
}
}
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_157_; 
v___x_153_ = lean_nat_add(v___x_93_, v_size_94_);
v___x_154_ = lean_nat_add(v___x_153_, v_size_95_);
lean_dec(v_size_95_);
v___x_155_ = lean_nat_add(v___x_153_, v_size_111_);
lean_dec(v___x_153_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_l_98_);
lean_ctor_set(v___x_109_, 3, v_impl_92_);
lean_ctor_set(v___x_109_, 2, v_v_85_);
lean_ctor_set(v___x_109_, 1, v_k_84_);
lean_ctor_set(v___x_109_, 0, v___x_155_);
v___x_157_ = v___x_109_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v_l_98_);
v___x_157_ = v_reuseFailAlloc_161_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_159_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_99_);
lean_ctor_set(v___x_89_, 3, v___x_157_);
lean_ctor_set(v___x_89_, 2, v_v_97_);
lean_ctor_set(v___x_89_, 1, v_k_96_);
lean_ctor_set(v___x_89_, 0, v___x_154_);
v___x_159_ = v___x_89_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_k_96_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_v_97_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_160_, 4, v_r_99_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
}
}
}
}
else
{
lean_object* v_size_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
v_size_168_ = lean_ctor_get(v_impl_92_, 0);
v___x_169_ = lean_nat_add(v___x_93_, v_size_168_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 3, v_impl_92_);
lean_ctor_set(v___x_89_, 0, v___x_169_);
v___x_171_ = v___x_89_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_r_87_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
else
{
if (!lean_is_scalar(v_r_87_))
{
lean_object* v_l_173_; 
v_l_173_ = lean_ctor_get(v_r_87_, 3);
lean_inc(v_l_173_);
if (!lean_is_scalar(v_l_173_))
{
lean_object* v_r_174_; 
v_r_174_ = lean_ctor_get(v_r_87_, 4);
lean_inc(v_r_174_);
if (!lean_is_scalar(v_r_174_))
{
lean_object* v_size_175_; lean_object* v_k_176_; lean_object* v_v_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_190_; 
v_size_175_ = lean_ctor_get(v_r_87_, 0);
v_k_176_ = lean_ctor_get(v_r_87_, 1);
v_v_177_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_190_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; lean_object* v_unused_192_; 
v_unused_191_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_192_);
v___x_179_ = v_r_87_;
v_isShared_180_ = v_isSharedCheck_190_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_v_177_);
lean_inc(v_k_176_);
lean_inc(v_size_175_);
lean_dec(v_r_87_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_190_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v_size_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v_size_181_ = lean_ctor_get(v_l_173_, 0);
v___x_182_ = lean_nat_add(v___x_93_, v_size_175_);
lean_dec(v_size_175_);
v___x_183_ = lean_nat_add(v___x_93_, v_size_181_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 4, v_l_173_);
lean_ctor_set(v___x_179_, 3, v_impl_92_);
lean_ctor_set(v___x_179_, 2, v_v_85_);
lean_ctor_set(v___x_179_, 1, v_k_84_);
lean_ctor_set(v___x_179_, 0, v___x_183_);
v___x_185_ = v___x_179_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_189_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_189_, 4, v_l_173_);
v___x_185_ = v_reuseFailAlloc_189_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_174_);
lean_ctor_set(v___x_89_, 3, v___x_185_);
lean_ctor_set(v___x_89_, 2, v_v_177_);
lean_ctor_set(v___x_89_, 1, v_k_176_);
lean_ctor_set(v___x_89_, 0, v___x_182_);
v___x_187_ = v___x_89_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_k_176_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_v_177_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v_r_174_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
}
else
{
lean_object* v_k_193_; lean_object* v_v_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_217_; 
v_k_193_ = lean_ctor_get(v_r_87_, 1);
v_v_194_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_217_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_217_ == 0)
{
lean_object* v_unused_218_; lean_object* v_unused_219_; lean_object* v_unused_220_; 
v_unused_218_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_218_);
v_unused_219_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_219_);
v_unused_220_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_220_);
v___x_196_ = v_r_87_;
v_isShared_197_ = v_isSharedCheck_217_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_v_194_);
lean_inc(v_k_193_);
lean_dec(v_r_87_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_217_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v_k_198_; lean_object* v_v_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_213_; 
v_k_198_ = lean_ctor_get(v_l_173_, 1);
v_v_199_ = lean_ctor_get(v_l_173_, 2);
v_isSharedCheck_213_ = !lean_is_exclusive(v_l_173_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; lean_object* v_unused_215_; lean_object* v_unused_216_; 
v_unused_214_ = lean_ctor_get(v_l_173_, 4);
lean_dec(v_unused_214_);
v_unused_215_ = lean_ctor_get(v_l_173_, 3);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_l_173_, 0);
lean_dec(v_unused_216_);
v___x_201_ = v_l_173_;
v_isShared_202_ = v_isSharedCheck_213_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_v_199_);
lean_inc(v_k_198_);
lean_dec(v_l_173_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_213_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = lean_unsigned_to_nat(3u);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 4, v_r_174_);
lean_ctor_set(v___x_201_, 3, v_r_174_);
lean_ctor_set(v___x_201_, 2, v_v_85_);
lean_ctor_set(v___x_201_, 1, v_k_84_);
lean_ctor_set(v___x_201_, 0, v___x_93_);
v___x_205_ = v___x_201_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_212_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_212_, 3, v_r_174_);
lean_ctor_set(v_reuseFailAlloc_212_, 4, v_r_174_);
v___x_205_ = v_reuseFailAlloc_212_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_207_; 
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 3, v_r_174_);
lean_ctor_set(v___x_196_, 0, v___x_93_);
v___x_207_ = v___x_196_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_k_193_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_v_194_);
lean_ctor_set(v_reuseFailAlloc_211_, 3, v_r_174_);
lean_ctor_set(v_reuseFailAlloc_211_, 4, v_r_174_);
v___x_207_ = v_reuseFailAlloc_211_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_object* v___x_209_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_207_);
lean_ctor_set(v___x_89_, 3, v___x_205_);
lean_ctor_set(v___x_89_, 2, v_v_199_);
lean_ctor_set(v___x_89_, 1, v_k_198_);
lean_ctor_set(v___x_89_, 0, v___x_203_);
v___x_209_ = v___x_89_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_k_198_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_v_199_);
lean_ctor_set(v_reuseFailAlloc_210_, 3, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_210_, 4, v___x_207_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_221_; 
v_r_221_ = lean_ctor_get(v_r_87_, 4);
lean_inc(v_r_221_);
if (!lean_is_scalar(v_r_221_))
{
lean_object* v_k_222_; lean_object* v_v_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_234_; 
v_k_222_ = lean_ctor_get(v_r_87_, 1);
v_v_223_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_234_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; lean_object* v_unused_236_; lean_object* v_unused_237_; 
v_unused_235_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_235_);
v_unused_236_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_237_);
v___x_225_ = v_r_87_;
v_isShared_226_ = v_isSharedCheck_234_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_v_223_);
lean_inc(v_k_222_);
lean_dec(v_r_87_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_234_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_227_ = lean_unsigned_to_nat(3u);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 4, v_l_173_);
lean_ctor_set(v___x_225_, 2, v_v_85_);
lean_ctor_set(v___x_225_, 1, v_k_84_);
lean_ctor_set(v___x_225_, 0, v___x_93_);
v___x_229_ = v___x_225_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_l_173_);
lean_ctor_set(v_reuseFailAlloc_233_, 4, v_l_173_);
v___x_229_ = v_reuseFailAlloc_233_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_231_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_221_);
lean_ctor_set(v___x_89_, 3, v___x_229_);
lean_ctor_set(v___x_89_, 2, v_v_223_);
lean_ctor_set(v___x_89_, 1, v_k_222_);
lean_ctor_set(v___x_89_, 0, v___x_227_);
v___x_231_ = v___x_89_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_k_222_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_v_223_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_r_221_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
else
{
lean_object* v_size_238_; lean_object* v_k_239_; lean_object* v_v_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_251_; 
v_size_238_ = lean_ctor_get(v_r_87_, 0);
v_k_239_ = lean_ctor_get(v_r_87_, 1);
v_v_240_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_251_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_251_ == 0)
{
lean_object* v_unused_252_; lean_object* v_unused_253_; 
v_unused_252_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_252_);
v_unused_253_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_253_);
v___x_242_ = v_r_87_;
v_isShared_243_ = v_isSharedCheck_251_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_v_240_);
lean_inc(v_k_239_);
lean_inc(v_size_238_);
lean_dec(v_r_87_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_251_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_245_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 3, v_r_221_);
v___x_245_ = v___x_242_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_size_238_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_k_239_);
lean_ctor_set(v_reuseFailAlloc_250_, 2, v_v_240_);
lean_ctor_set(v_reuseFailAlloc_250_, 3, v_r_221_);
lean_ctor_set(v_reuseFailAlloc_250_, 4, v_r_221_);
v___x_245_ = v_reuseFailAlloc_250_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_246_ = lean_unsigned_to_nat(2u);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_245_);
lean_ctor_set(v___x_89_, 3, v_r_221_);
lean_ctor_set(v___x_89_, 0, v___x_246_);
v___x_248_ = v___x_89_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_249_, 3, v_r_221_);
lean_ctor_set(v_reuseFailAlloc_249_, 4, v___x_245_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
}
}
else
{
lean_object* v___x_255_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 3, v_r_87_);
lean_ctor_set(v___x_89_, 0, v___x_93_);
v___x_255_ = v___x_89_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v_r_87_);
lean_ctor_set(v_reuseFailAlloc_256_, 4, v_r_87_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
case 1:
{
lean_del_object(v___x_89_);
lean_dec(v_v_85_);
lean_dec(v_k_84_);
if (!lean_is_scalar(v_l_86_))
{
if (!lean_is_scalar(v_r_87_))
{
lean_object* v_size_257_; lean_object* v_k_258_; lean_object* v_v_259_; lean_object* v_l_260_; lean_object* v_r_261_; lean_object* v_size_262_; lean_object* v_k_263_; lean_object* v_v_264_; lean_object* v_l_265_; lean_object* v_r_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v_size_257_ = lean_ctor_get(v_l_86_, 0);
v_k_258_ = lean_ctor_get(v_l_86_, 1);
v_v_259_ = lean_ctor_get(v_l_86_, 2);
v_l_260_ = lean_ctor_get(v_l_86_, 3);
v_r_261_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_261_);
v_size_262_ = lean_ctor_get(v_r_87_, 0);
v_k_263_ = lean_ctor_get(v_r_87_, 1);
v_v_264_ = lean_ctor_get(v_r_87_, 2);
v_l_265_ = lean_ctor_get(v_r_87_, 3);
lean_inc(v_l_265_);
v_r_266_ = lean_ctor_get(v_r_87_, 4);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = lean_nat_dec_lt(v_size_257_, v_size_262_);
if (v___x_268_ == 0)
{
lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_404_; 
lean_inc(v_l_260_);
lean_inc(v_v_259_);
lean_inc(v_k_258_);
v_isSharedCheck_404_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_404_ == 0)
{
lean_object* v_unused_405_; lean_object* v_unused_406_; lean_object* v_unused_407_; lean_object* v_unused_408_; lean_object* v_unused_409_; 
v_unused_405_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_405_);
v_unused_406_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_406_);
v_unused_407_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_407_);
v_unused_408_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_408_);
v_unused_409_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_409_);
v___x_270_ = v_l_86_;
v_isShared_271_ = v_isSharedCheck_404_;
goto v_resetjp_269_;
}
else
{
lean_dec(v_l_86_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_404_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
lean_object* v___x_272_; lean_object* v_tree_273_; 
v___x_272_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_258_, v_v_259_, v_l_260_, v_r_261_);
v_tree_273_ = lean_ctor_get(v___x_272_, 2);
if (!lean_is_scalar(v_tree_273_))
{
lean_object* v_k_274_; lean_object* v_v_275_; lean_object* v_size_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
lean_inc_ref(v_tree_273_);
v_k_274_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_k_274_);
v_v_275_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_v_275_);
lean_dec_ref(v___x_272_);
v_size_276_ = lean_ctor_get(v_tree_273_, 0);
v___x_277_ = lean_unsigned_to_nat(3u);
v___x_278_ = lean_nat_mul(v___x_277_, v_size_276_);
v___x_279_ = lean_nat_dec_lt(v___x_278_, v_size_262_);
lean_dec(v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
lean_dec(v_l_265_);
v___x_280_ = lean_nat_add(v___x_267_, v_size_276_);
v___x_281_ = lean_nat_add(v___x_280_, v_size_262_);
lean_dec(v___x_280_);
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v_r_87_);
lean_ctor_set(v___x_270_, 3, v_tree_273_);
lean_ctor_set(v___x_270_, 2, v_v_275_);
lean_ctor_set(v___x_270_, 1, v_k_274_);
lean_ctor_set(v___x_270_, 0, v___x_281_);
v___x_283_ = v___x_270_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_274_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_275_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_tree_273_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v_r_87_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
else
{
lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_339_; 
lean_inc(v_r_266_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
lean_inc(v_size_262_);
v_isSharedCheck_339_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_339_ == 0)
{
lean_object* v_unused_340_; lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_340_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_340_);
v_unused_341_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_344_);
v___x_286_ = v_r_87_;
v_isShared_287_ = v_isSharedCheck_339_;
goto v_resetjp_285_;
}
else
{
lean_dec(v_r_87_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_339_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v_size_288_; lean_object* v_k_289_; lean_object* v_v_290_; lean_object* v_l_291_; lean_object* v_r_292_; lean_object* v_size_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v_size_288_ = lean_ctor_get(v_l_265_, 0);
v_k_289_ = lean_ctor_get(v_l_265_, 1);
v_v_290_ = lean_ctor_get(v_l_265_, 2);
v_l_291_ = lean_ctor_get(v_l_265_, 3);
v_r_292_ = lean_ctor_get(v_l_265_, 4);
v_size_293_ = lean_ctor_get(v_r_266_, 0);
v___x_294_ = lean_unsigned_to_nat(2u);
v___x_295_ = lean_nat_mul(v___x_294_, v_size_293_);
v___x_296_ = lean_nat_dec_lt(v_size_288_, v___x_295_);
lean_dec(v___x_295_);
if (v___x_296_ == 0)
{
lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_324_; 
lean_inc(v_r_292_);
lean_inc(v_l_291_);
lean_inc(v_v_290_);
lean_inc(v_k_289_);
v_isSharedCheck_324_ = !lean_is_exclusive(v_l_265_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; lean_object* v_unused_326_; lean_object* v_unused_327_; lean_object* v_unused_328_; lean_object* v_unused_329_; 
v_unused_325_ = lean_ctor_get(v_l_265_, 4);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_l_265_, 3);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_l_265_, 2);
lean_dec(v_unused_327_);
v_unused_328_ = lean_ctor_get(v_l_265_, 1);
lean_dec(v_unused_328_);
v_unused_329_ = lean_ctor_get(v_l_265_, 0);
lean_dec(v_unused_329_);
v___x_298_ = v_l_265_;
v_isShared_299_ = v_isSharedCheck_324_;
goto v_resetjp_297_;
}
else
{
lean_dec(v_l_265_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_324_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___y_303_; lean_object* v___y_304_; lean_object* v___y_305_; lean_object* v___y_314_; 
v___x_300_ = lean_nat_add(v___x_267_, v_size_276_);
v___x_301_ = lean_nat_add(v___x_300_, v_size_262_);
lean_dec(v_size_262_);
if (!lean_is_scalar(v_l_291_))
{
lean_object* v_size_322_; 
v_size_322_ = lean_ctor_get(v_l_291_, 0);
lean_inc(v_size_322_);
v___y_314_ = v_size_322_;
goto v___jp_313_;
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_unsigned_to_nat(0u);
v___y_314_ = v___x_323_;
goto v___jp_313_;
}
v___jp_302_:
{
lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_306_ = lean_nat_add(v___y_303_, v___y_305_);
lean_dec(v___y_305_);
lean_dec(v___y_303_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 4, v_r_266_);
lean_ctor_set(v___x_298_, 3, v_r_292_);
lean_ctor_set(v___x_298_, 2, v_v_264_);
lean_ctor_set(v___x_298_, 1, v_k_263_);
lean_ctor_set(v___x_298_, 0, v___x_306_);
v___x_308_ = v___x_298_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_312_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_312_, 3, v_r_292_);
lean_ctor_set(v_reuseFailAlloc_312_, 4, v_r_266_);
v___x_308_ = v_reuseFailAlloc_312_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
lean_object* v___x_310_; 
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 4, v___x_308_);
lean_ctor_set(v___x_286_, 3, v___y_304_);
lean_ctor_set(v___x_286_, 2, v_v_290_);
lean_ctor_set(v___x_286_, 1, v_k_289_);
lean_ctor_set(v___x_286_, 0, v___x_301_);
v___x_310_ = v___x_286_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_k_289_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_v_290_);
lean_ctor_set(v_reuseFailAlloc_311_, 3, v___y_304_);
lean_ctor_set(v_reuseFailAlloc_311_, 4, v___x_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
v___jp_313_:
{
lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_315_ = lean_nat_add(v___x_300_, v___y_314_);
lean_dec(v___y_314_);
lean_dec(v___x_300_);
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v_l_291_);
lean_ctor_set(v___x_270_, 3, v_tree_273_);
lean_ctor_set(v___x_270_, 2, v_v_275_);
lean_ctor_set(v___x_270_, 1, v_k_274_);
lean_ctor_set(v___x_270_, 0, v___x_315_);
v___x_317_ = v___x_270_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_315_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_274_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_275_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_tree_273_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v_l_291_);
v___x_317_ = v_reuseFailAlloc_321_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; 
v___x_318_ = lean_nat_add(v___x_267_, v_size_293_);
if (!lean_is_scalar(v_r_292_))
{
lean_object* v_size_319_; 
v_size_319_ = lean_ctor_get(v_r_292_, 0);
lean_inc(v_size_319_);
v___y_303_ = v___x_318_;
v___y_304_ = v___x_317_;
v___y_305_ = v_size_319_;
goto v___jp_302_;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v___y_303_ = v___x_318_;
v___y_304_ = v___x_317_;
v___y_305_ = v___x_320_;
goto v___jp_302_;
}
}
}
}
}
else
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_330_ = lean_nat_add(v___x_267_, v_size_276_);
v___x_331_ = lean_nat_add(v___x_330_, v_size_262_);
lean_dec(v_size_262_);
v___x_332_ = lean_nat_add(v___x_330_, v_size_288_);
lean_dec(v___x_330_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 4, v_l_265_);
lean_ctor_set(v___x_286_, 3, v_tree_273_);
lean_ctor_set(v___x_286_, 2, v_v_275_);
lean_ctor_set(v___x_286_, 1, v_k_274_);
lean_ctor_set(v___x_286_, 0, v___x_332_);
v___x_334_ = v___x_286_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_k_274_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_v_275_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v_tree_273_);
lean_ctor_set(v_reuseFailAlloc_338_, 4, v_l_265_);
v___x_334_ = v_reuseFailAlloc_338_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
lean_object* v___x_336_; 
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v_r_266_);
lean_ctor_set(v___x_270_, 3, v___x_334_);
lean_ctor_set(v___x_270_, 2, v_v_264_);
lean_ctor_set(v___x_270_, 1, v_k_263_);
lean_ctor_set(v___x_270_, 0, v___x_331_);
v___x_336_ = v___x_270_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_337_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_337_, 3, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_337_, 4, v_r_266_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
}
}
else
{
lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_398_; 
lean_inc(v_r_266_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
lean_inc(v_size_262_);
v_isSharedCheck_398_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; lean_object* v_unused_400_; lean_object* v_unused_401_; lean_object* v_unused_402_; lean_object* v_unused_403_; 
v_unused_399_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_400_);
v_unused_401_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_401_);
v_unused_402_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_402_);
v_unused_403_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_403_);
v___x_346_ = v_r_87_;
v_isShared_347_ = v_isSharedCheck_398_;
goto v_resetjp_345_;
}
else
{
lean_dec(v_r_87_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_398_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
if (!lean_is_scalar(v_l_265_))
{
if (!lean_is_scalar(v_r_266_))
{
lean_object* v_k_348_; lean_object* v_v_349_; lean_object* v_size_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_354_; 
lean_inc(v_tree_273_);
v_k_348_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_k_348_);
v_v_349_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_v_349_);
lean_dec_ref(v___x_272_);
v_size_350_ = lean_ctor_get(v_l_265_, 0);
v___x_351_ = lean_nat_add(v___x_267_, v_size_262_);
lean_dec(v_size_262_);
v___x_352_ = lean_nat_add(v___x_267_, v_size_350_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 4, v_l_265_);
lean_ctor_set(v___x_346_, 3, v_tree_273_);
lean_ctor_set(v___x_346_, 2, v_v_349_);
lean_ctor_set(v___x_346_, 1, v_k_348_);
lean_ctor_set(v___x_346_, 0, v___x_352_);
v___x_354_ = v___x_346_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_k_348_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_v_349_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v_tree_273_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v_l_265_);
v___x_354_ = v_reuseFailAlloc_358_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_356_; 
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v_r_266_);
lean_ctor_set(v___x_270_, 3, v___x_354_);
lean_ctor_set(v___x_270_, 2, v_v_264_);
lean_ctor_set(v___x_270_, 1, v_k_263_);
lean_ctor_set(v___x_270_, 0, v___x_351_);
v___x_356_ = v___x_270_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v_r_266_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
}
else
{
lean_object* v_k_359_; lean_object* v_v_360_; lean_object* v_k_361_; lean_object* v_v_362_; lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_376_; 
lean_dec(v_size_262_);
v_k_359_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_k_359_);
v_v_360_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_v_360_);
lean_dec_ref(v___x_272_);
v_k_361_ = lean_ctor_get(v_l_265_, 1);
v_v_362_ = lean_ctor_get(v_l_265_, 2);
v_isSharedCheck_376_ = !lean_is_exclusive(v_l_265_);
if (v_isSharedCheck_376_ == 0)
{
lean_object* v_unused_377_; lean_object* v_unused_378_; lean_object* v_unused_379_; 
v_unused_377_ = lean_ctor_get(v_l_265_, 4);
lean_dec(v_unused_377_);
v_unused_378_ = lean_ctor_get(v_l_265_, 3);
lean_dec(v_unused_378_);
v_unused_379_ = lean_ctor_get(v_l_265_, 0);
lean_dec(v_unused_379_);
v___x_364_ = v_l_265_;
v_isShared_365_ = v_isSharedCheck_376_;
goto v_resetjp_363_;
}
else
{
lean_inc(v_v_362_);
lean_inc(v_k_361_);
lean_dec(v_l_265_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_376_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = lean_unsigned_to_nat(3u);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 4, v_r_266_);
lean_ctor_set(v___x_364_, 3, v_r_266_);
lean_ctor_set(v___x_364_, 2, v_v_360_);
lean_ctor_set(v___x_364_, 1, v_k_359_);
lean_ctor_set(v___x_364_, 0, v___x_267_);
v___x_368_ = v___x_364_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_k_359_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v_v_360_);
lean_ctor_set(v_reuseFailAlloc_375_, 3, v_r_266_);
lean_ctor_set(v_reuseFailAlloc_375_, 4, v_r_266_);
v___x_368_ = v_reuseFailAlloc_375_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_370_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 3, v_r_266_);
lean_ctor_set(v___x_346_, 0, v___x_267_);
v___x_370_ = v___x_346_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_374_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_374_, 3, v_r_266_);
lean_ctor_set(v_reuseFailAlloc_374_, 4, v_r_266_);
v___x_370_ = v_reuseFailAlloc_374_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
lean_object* v___x_372_; 
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v___x_370_);
lean_ctor_set(v___x_270_, 3, v___x_368_);
lean_ctor_set(v___x_270_, 2, v_v_362_);
lean_ctor_set(v___x_270_, 1, v_k_361_);
lean_ctor_set(v___x_270_, 0, v___x_366_);
v___x_372_ = v___x_270_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_k_361_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v_v_362_);
lean_ctor_set(v_reuseFailAlloc_373_, 3, v___x_368_);
lean_ctor_set(v_reuseFailAlloc_373_, 4, v___x_370_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_266_))
{
lean_object* v_k_380_; lean_object* v_v_381_; lean_object* v___x_382_; lean_object* v___x_384_; 
lean_dec(v_size_262_);
v_k_380_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_k_380_);
v_v_381_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_v_381_);
lean_dec_ref(v___x_272_);
v___x_382_ = lean_unsigned_to_nat(3u);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 4, v_l_265_);
lean_ctor_set(v___x_346_, 2, v_v_381_);
lean_ctor_set(v___x_346_, 1, v_k_380_);
lean_ctor_set(v___x_346_, 0, v___x_267_);
v___x_384_ = v___x_346_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_k_380_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_v_381_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_l_265_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v_l_265_);
v___x_384_ = v_reuseFailAlloc_388_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_386_; 
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v_r_266_);
lean_ctor_set(v___x_270_, 3, v___x_384_);
lean_ctor_set(v___x_270_, 2, v_v_264_);
lean_ctor_set(v___x_270_, 1, v_k_263_);
lean_ctor_set(v___x_270_, 0, v___x_382_);
v___x_386_ = v___x_270_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v___x_384_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v_r_266_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
else
{
lean_object* v_k_389_; lean_object* v_v_390_; lean_object* v___x_392_; 
v_k_389_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_k_389_);
v_v_390_ = lean_ctor_get(v___x_272_, 1);
lean_inc(v_v_390_);
lean_dec_ref(v___x_272_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 3, v_r_266_);
v___x_392_ = v___x_346_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_size_262_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_397_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_397_, 3, v_r_266_);
lean_ctor_set(v_reuseFailAlloc_397_, 4, v_r_266_);
v___x_392_ = v_reuseFailAlloc_397_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_393_ = lean_unsigned_to_nat(2u);
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 4, v___x_392_);
lean_ctor_set(v___x_270_, 3, v_r_266_);
lean_ctor_set(v___x_270_, 2, v_v_390_);
lean_ctor_set(v___x_270_, 1, v_k_389_);
lean_ctor_set(v___x_270_, 0, v___x_393_);
v___x_395_ = v___x_270_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_393_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_k_389_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_v_390_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_r_266_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v___x_392_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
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
lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_553_; 
lean_inc(v_r_266_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
v_isSharedCheck_553_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; lean_object* v_unused_555_; lean_object* v_unused_556_; lean_object* v_unused_557_; lean_object* v_unused_558_; 
v_unused_554_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_555_);
v_unused_556_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_557_);
v_unused_558_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_558_);
v___x_411_ = v_r_87_;
v_isShared_412_ = v_isSharedCheck_553_;
goto v_resetjp_410_;
}
else
{
lean_dec(v_r_87_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_553_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; lean_object* v_tree_414_; 
v___x_413_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_263_, v_v_264_, v_l_265_, v_r_266_);
v_tree_414_ = lean_ctor_get(v___x_413_, 2);
if (!lean_is_scalar(v_tree_414_))
{
lean_object* v_k_415_; lean_object* v_v_416_; lean_object* v_size_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
lean_inc_ref(v_tree_414_);
v_k_415_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_k_415_);
v_v_416_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_v_416_);
lean_dec_ref(v___x_413_);
v_size_417_ = lean_ctor_get(v_tree_414_, 0);
v___x_418_ = lean_unsigned_to_nat(3u);
v___x_419_ = lean_nat_mul(v___x_418_, v_size_417_);
v___x_420_ = lean_nat_dec_lt(v___x_419_, v_size_257_);
lean_dec(v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
lean_dec(v_r_261_);
v___x_421_ = lean_nat_add(v___x_267_, v_size_257_);
v___x_422_ = lean_nat_add(v___x_421_, v_size_417_);
lean_dec(v___x_421_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_tree_414_);
lean_ctor_set(v___x_411_, 3, v_l_86_);
lean_ctor_set(v___x_411_, 2, v_v_416_);
lean_ctor_set(v___x_411_, 1, v_k_415_);
lean_ctor_set(v___x_411_, 0, v___x_422_);
v___x_424_ = v___x_411_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_k_415_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_v_416_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v_tree_414_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
else
{
lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_482_; 
lean_inc(v_l_260_);
lean_inc(v_v_259_);
lean_inc(v_k_258_);
lean_inc(v_size_257_);
v_isSharedCheck_482_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_482_ == 0)
{
lean_object* v_unused_483_; lean_object* v_unused_484_; lean_object* v_unused_485_; lean_object* v_unused_486_; lean_object* v_unused_487_; 
v_unused_483_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_483_);
v_unused_484_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_484_);
v_unused_485_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_487_);
v___x_427_ = v_l_86_;
v_isShared_428_ = v_isSharedCheck_482_;
goto v_resetjp_426_;
}
else
{
lean_dec(v_l_86_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_482_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v_size_429_; lean_object* v_size_430_; lean_object* v_k_431_; lean_object* v_v_432_; lean_object* v_l_433_; lean_object* v_r_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
v_size_429_ = lean_ctor_get(v_l_260_, 0);
v_size_430_ = lean_ctor_get(v_r_261_, 0);
v_k_431_ = lean_ctor_get(v_r_261_, 1);
v_v_432_ = lean_ctor_get(v_r_261_, 2);
v_l_433_ = lean_ctor_get(v_r_261_, 3);
v_r_434_ = lean_ctor_get(v_r_261_, 4);
v___x_435_ = lean_unsigned_to_nat(2u);
v___x_436_ = lean_nat_mul(v___x_435_, v_size_429_);
v___x_437_ = lean_nat_dec_lt(v_size_430_, v___x_436_);
lean_dec(v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_466_; 
lean_inc(v_r_434_);
lean_inc(v_l_433_);
lean_inc(v_v_432_);
lean_inc(v_k_431_);
v_isSharedCheck_466_ = !lean_is_exclusive(v_r_261_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; lean_object* v_unused_471_; 
v_unused_467_ = lean_ctor_get(v_r_261_, 4);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_r_261_, 3);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_r_261_, 2);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_r_261_, 1);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_r_261_, 0);
lean_dec(v_unused_471_);
v___x_439_ = v_r_261_;
v_isShared_440_ = v_isSharedCheck_466_;
goto v_resetjp_438_;
}
else
{
lean_dec(v_r_261_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_466_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___x_454_; lean_object* v___y_456_; 
v___x_441_ = lean_nat_add(v___x_267_, v_size_257_);
lean_dec(v_size_257_);
v___x_442_ = lean_nat_add(v___x_441_, v_size_417_);
lean_dec(v___x_441_);
v___x_454_ = lean_nat_add(v___x_267_, v_size_429_);
if (!lean_is_scalar(v_l_433_))
{
lean_object* v_size_464_; 
v_size_464_ = lean_ctor_get(v_l_433_, 0);
lean_inc(v_size_464_);
v___y_456_ = v_size_464_;
goto v___jp_455_;
}
else
{
lean_object* v___x_465_; 
v___x_465_ = lean_unsigned_to_nat(0u);
v___y_456_ = v___x_465_;
goto v___jp_455_;
}
v___jp_443_:
{
lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_447_ = lean_nat_add(v___y_444_, v___y_446_);
lean_dec(v___y_446_);
lean_dec(v___y_444_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 4, v_tree_414_);
lean_ctor_set(v___x_439_, 3, v_r_434_);
lean_ctor_set(v___x_439_, 2, v_v_416_);
lean_ctor_set(v___x_439_, 1, v_k_415_);
lean_ctor_set(v___x_439_, 0, v___x_447_);
v___x_449_ = v___x_439_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_k_415_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_v_416_);
lean_ctor_set(v_reuseFailAlloc_453_, 3, v_r_434_);
lean_ctor_set(v_reuseFailAlloc_453_, 4, v_tree_414_);
v___x_449_ = v_reuseFailAlloc_453_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v___x_449_);
lean_ctor_set(v___x_411_, 3, v___y_445_);
lean_ctor_set(v___x_411_, 2, v_v_432_);
lean_ctor_set(v___x_411_, 1, v_k_431_);
lean_ctor_set(v___x_411_, 0, v___x_442_);
v___x_451_ = v___x_411_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_442_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_k_431_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_v_432_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v___y_445_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v___x_449_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
v___jp_455_:
{
lean_object* v___x_457_; lean_object* v___x_459_; 
v___x_457_ = lean_nat_add(v___x_454_, v___y_456_);
lean_dec(v___y_456_);
lean_dec(v___x_454_);
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 4, v_l_433_);
lean_ctor_set(v___x_427_, 0, v___x_457_);
v___x_459_ = v___x_427_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_463_, 4, v_l_433_);
v___x_459_ = v_reuseFailAlloc_463_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; 
v___x_460_ = lean_nat_add(v___x_267_, v_size_417_);
if (!lean_is_scalar(v_r_434_))
{
lean_object* v_size_461_; 
v_size_461_ = lean_ctor_get(v_r_434_, 0);
lean_inc(v_size_461_);
v___y_444_ = v___x_460_;
v___y_445_ = v___x_459_;
v___y_446_ = v_size_461_;
goto v___jp_443_;
}
else
{
lean_object* v___x_462_; 
v___x_462_ = lean_unsigned_to_nat(0u);
v___y_444_ = v___x_460_;
v___y_445_ = v___x_459_;
v___y_446_ = v___x_462_;
goto v___jp_443_;
}
}
}
}
}
else
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_472_ = lean_nat_add(v___x_267_, v_size_257_);
lean_dec(v_size_257_);
v___x_473_ = lean_nat_add(v___x_472_, v_size_417_);
lean_dec(v___x_472_);
v___x_474_ = lean_nat_add(v___x_267_, v_size_417_);
v___x_475_ = lean_nat_add(v___x_474_, v_size_430_);
lean_dec(v___x_474_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_tree_414_);
lean_ctor_set(v___x_411_, 3, v_r_261_);
lean_ctor_set(v___x_411_, 2, v_v_416_);
lean_ctor_set(v___x_411_, 1, v_k_415_);
lean_ctor_set(v___x_411_, 0, v___x_475_);
v___x_477_ = v___x_411_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v_k_415_);
lean_ctor_set(v_reuseFailAlloc_481_, 2, v_v_416_);
lean_ctor_set(v_reuseFailAlloc_481_, 3, v_r_261_);
lean_ctor_set(v_reuseFailAlloc_481_, 4, v_tree_414_);
v___x_477_ = v_reuseFailAlloc_481_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
lean_object* v___x_479_; 
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 4, v___x_477_);
lean_ctor_set(v___x_427_, 0, v___x_473_);
v___x_479_ = v___x_427_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_473_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_480_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_480_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_480_, 4, v___x_477_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_260_))
{
lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_511_; 
lean_inc_ref(v_l_260_);
lean_inc(v_v_259_);
lean_inc(v_k_258_);
lean_inc(v_size_257_);
v_isSharedCheck_511_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_511_ == 0)
{
lean_object* v_unused_512_; lean_object* v_unused_513_; lean_object* v_unused_514_; lean_object* v_unused_515_; lean_object* v_unused_516_; 
v_unused_512_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_512_);
v_unused_513_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_513_);
v_unused_514_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_514_);
v_unused_515_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_515_);
v_unused_516_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_516_);
v___x_489_ = v_l_86_;
v_isShared_490_ = v_isSharedCheck_511_;
goto v_resetjp_488_;
}
else
{
lean_dec(v_l_86_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_511_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
if (!lean_is_scalar(v_r_261_))
{
lean_object* v_k_491_; lean_object* v_v_492_; lean_object* v_size_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_497_; 
lean_inc(v_tree_414_);
v_k_491_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_k_491_);
v_v_492_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_v_492_);
lean_dec_ref(v___x_413_);
v_size_493_ = lean_ctor_get(v_r_261_, 0);
v___x_494_ = lean_nat_add(v___x_267_, v_size_257_);
lean_dec(v_size_257_);
v___x_495_ = lean_nat_add(v___x_267_, v_size_493_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_tree_414_);
lean_ctor_set(v___x_411_, 3, v_r_261_);
lean_ctor_set(v___x_411_, 2, v_v_492_);
lean_ctor_set(v___x_411_, 1, v_k_491_);
lean_ctor_set(v___x_411_, 0, v___x_495_);
v___x_497_ = v___x_411_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_k_491_);
lean_ctor_set(v_reuseFailAlloc_501_, 2, v_v_492_);
lean_ctor_set(v_reuseFailAlloc_501_, 3, v_r_261_);
lean_ctor_set(v_reuseFailAlloc_501_, 4, v_tree_414_);
v___x_497_ = v_reuseFailAlloc_501_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_499_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 4, v___x_497_);
lean_ctor_set(v___x_489_, 0, v___x_494_);
v___x_499_ = v___x_489_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_500_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_500_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_500_, 4, v___x_497_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
else
{
lean_object* v_k_502_; lean_object* v_v_503_; lean_object* v___x_504_; lean_object* v___x_506_; 
lean_dec(v_size_257_);
v_k_502_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_k_502_);
v_v_503_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_v_503_);
lean_dec_ref(v___x_413_);
v___x_504_ = lean_unsigned_to_nat(3u);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_r_261_);
lean_ctor_set(v___x_411_, 3, v_r_261_);
lean_ctor_set(v___x_411_, 2, v_v_503_);
lean_ctor_set(v___x_411_, 1, v_k_502_);
lean_ctor_set(v___x_411_, 0, v___x_267_);
v___x_506_ = v___x_411_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_k_502_);
lean_ctor_set(v_reuseFailAlloc_510_, 2, v_v_503_);
lean_ctor_set(v_reuseFailAlloc_510_, 3, v_r_261_);
lean_ctor_set(v_reuseFailAlloc_510_, 4, v_r_261_);
v___x_506_ = v_reuseFailAlloc_510_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_508_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 4, v___x_506_);
lean_ctor_set(v___x_489_, 0, v___x_504_);
v___x_508_ = v___x_489_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v___x_504_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_509_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_509_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_509_, 4, v___x_506_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_261_))
{
lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_541_; 
lean_inc(v_l_260_);
lean_inc(v_v_259_);
lean_inc(v_k_258_);
v_isSharedCheck_541_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; lean_object* v_unused_543_; lean_object* v_unused_544_; lean_object* v_unused_545_; lean_object* v_unused_546_; 
v_unused_542_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_542_);
v_unused_543_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_543_);
v_unused_544_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_544_);
v_unused_545_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_545_);
v_unused_546_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_546_);
v___x_518_ = v_l_86_;
v_isShared_519_ = v_isSharedCheck_541_;
goto v_resetjp_517_;
}
else
{
lean_dec(v_l_86_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_541_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v_k_520_; lean_object* v_v_521_; lean_object* v_k_522_; lean_object* v_v_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_537_; 
v_k_520_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_k_520_);
v_v_521_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_v_521_);
lean_dec_ref(v___x_413_);
v_k_522_ = lean_ctor_get(v_r_261_, 1);
v_v_523_ = lean_ctor_get(v_r_261_, 2);
v_isSharedCheck_537_ = !lean_is_exclusive(v_r_261_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; lean_object* v_unused_539_; lean_object* v_unused_540_; 
v_unused_538_ = lean_ctor_get(v_r_261_, 4);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_r_261_, 3);
lean_dec(v_unused_539_);
v_unused_540_ = lean_ctor_get(v_r_261_, 0);
lean_dec(v_unused_540_);
v___x_525_ = v_r_261_;
v_isShared_526_ = v_isSharedCheck_537_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_v_523_);
lean_inc(v_k_522_);
lean_dec(v_r_261_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_537_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_527_ = lean_unsigned_to_nat(3u);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 4, v_l_260_);
lean_ctor_set(v___x_525_, 3, v_l_260_);
lean_ctor_set(v___x_525_, 2, v_v_259_);
lean_ctor_set(v___x_525_, 1, v_k_258_);
lean_ctor_set(v___x_525_, 0, v___x_267_);
v___x_529_ = v___x_525_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_536_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_536_, 4, v_l_260_);
v___x_529_ = v_reuseFailAlloc_536_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_531_; 
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_l_260_);
lean_ctor_set(v___x_411_, 3, v_l_260_);
lean_ctor_set(v___x_411_, 2, v_v_521_);
lean_ctor_set(v___x_411_, 1, v_k_520_);
lean_ctor_set(v___x_411_, 0, v___x_267_);
v___x_531_ = v___x_411_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_k_520_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v_v_521_);
lean_ctor_set(v_reuseFailAlloc_535_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_535_, 4, v_l_260_);
v___x_531_ = v_reuseFailAlloc_535_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
lean_object* v___x_533_; 
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 4, v___x_531_);
lean_ctor_set(v___x_518_, 3, v___x_529_);
lean_ctor_set(v___x_518_, 2, v_v_523_);
lean_ctor_set(v___x_518_, 1, v_k_522_);
lean_ctor_set(v___x_518_, 0, v___x_527_);
v___x_533_ = v___x_518_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_k_522_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_v_523_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v___x_529_);
lean_ctor_set(v_reuseFailAlloc_534_, 4, v___x_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
}
}
else
{
lean_object* v_k_547_; lean_object* v_v_548_; lean_object* v___x_549_; lean_object* v___x_551_; 
v_k_547_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_k_547_);
v_v_548_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_v_548_);
lean_dec_ref(v___x_413_);
v___x_549_ = lean_unsigned_to_nat(2u);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_r_261_);
lean_ctor_set(v___x_411_, 3, v_l_86_);
lean_ctor_set(v___x_411_, 2, v_v_548_);
lean_ctor_set(v___x_411_, 1, v_k_547_);
lean_ctor_set(v___x_411_, 0, v___x_549_);
v___x_551_ = v___x_411_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_549_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v_r_261_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
}
}
}
else
{
return v_l_86_;
}
}
else
{
return v_r_87_;
}
}
case 2:
{
lean_object* v_impl_559_; lean_object* v___x_560_; 
v_impl_559_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_82_, v_r_87_);
v___x_560_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_559_))
{
if (!lean_is_scalar(v_l_86_))
{
lean_object* v_size_561_; lean_object* v_size_562_; lean_object* v_k_563_; lean_object* v_v_564_; lean_object* v_l_565_; lean_object* v_r_566_; lean_object* v___x_567_; lean_object* v___x_568_; uint8_t v___x_569_; 
v_size_561_ = lean_ctor_get(v_impl_559_, 0);
v_size_562_ = lean_ctor_get(v_l_86_, 0);
v_k_563_ = lean_ctor_get(v_l_86_, 1);
v_v_564_ = lean_ctor_get(v_l_86_, 2);
v_l_565_ = lean_ctor_get(v_l_86_, 3);
v_r_566_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_566_);
v___x_567_ = lean_unsigned_to_nat(3u);
v___x_568_ = lean_nat_mul(v___x_567_, v_size_561_);
v___x_569_ = lean_nat_dec_lt(v___x_568_, v_size_562_);
lean_dec(v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_573_; 
lean_dec(v_r_566_);
v___x_570_ = lean_nat_add(v___x_560_, v_size_562_);
v___x_571_ = lean_nat_add(v___x_570_, v_size_561_);
lean_dec(v___x_570_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_impl_559_);
lean_ctor_set(v___x_89_, 0, v___x_571_);
v___x_573_ = v___x_89_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_574_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_574_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_574_, 4, v_impl_559_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
else
{
lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_631_; 
lean_inc(v_l_565_);
lean_inc(v_v_564_);
lean_inc(v_k_563_);
lean_inc(v_size_562_);
v_isSharedCheck_631_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_631_ == 0)
{
lean_object* v_unused_632_; lean_object* v_unused_633_; lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; 
v_unused_632_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_632_);
v_unused_633_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_633_);
v_unused_634_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_636_);
v___x_576_ = v_l_86_;
v_isShared_577_ = v_isSharedCheck_631_;
goto v_resetjp_575_;
}
else
{
lean_dec(v_l_86_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_631_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v_size_578_; lean_object* v_size_579_; lean_object* v_k_580_; lean_object* v_v_581_; lean_object* v_l_582_; lean_object* v_r_583_; lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v_size_578_ = lean_ctor_get(v_l_565_, 0);
v_size_579_ = lean_ctor_get(v_r_566_, 0);
v_k_580_ = lean_ctor_get(v_r_566_, 1);
v_v_581_ = lean_ctor_get(v_r_566_, 2);
v_l_582_ = lean_ctor_get(v_r_566_, 3);
v_r_583_ = lean_ctor_get(v_r_566_, 4);
v___x_584_ = lean_unsigned_to_nat(2u);
v___x_585_ = lean_nat_mul(v___x_584_, v_size_578_);
v___x_586_ = lean_nat_dec_lt(v_size_579_, v___x_585_);
lean_dec(v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_615_; 
lean_inc(v_r_583_);
lean_inc(v_l_582_);
lean_inc(v_v_581_);
lean_inc(v_k_580_);
v_isSharedCheck_615_ = !lean_is_exclusive(v_r_566_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; lean_object* v_unused_617_; lean_object* v_unused_618_; lean_object* v_unused_619_; lean_object* v_unused_620_; 
v_unused_616_ = lean_ctor_get(v_r_566_, 4);
lean_dec(v_unused_616_);
v_unused_617_ = lean_ctor_get(v_r_566_, 3);
lean_dec(v_unused_617_);
v_unused_618_ = lean_ctor_get(v_r_566_, 2);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v_r_566_, 1);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_r_566_, 0);
lean_dec(v_unused_620_);
v___x_588_ = v_r_566_;
v_isShared_589_ = v_isSharedCheck_615_;
goto v_resetjp_587_;
}
else
{
lean_dec(v_r_566_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_615_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___x_603_; lean_object* v___y_605_; 
v___x_590_ = lean_nat_add(v___x_560_, v_size_562_);
lean_dec(v_size_562_);
v___x_591_ = lean_nat_add(v___x_590_, v_size_561_);
lean_dec(v___x_590_);
v___x_603_ = lean_nat_add(v___x_560_, v_size_578_);
if (!lean_is_scalar(v_l_582_))
{
lean_object* v_size_613_; 
v_size_613_ = lean_ctor_get(v_l_582_, 0);
lean_inc(v_size_613_);
v___y_605_ = v_size_613_;
goto v___jp_604_;
}
else
{
lean_object* v___x_614_; 
v___x_614_ = lean_unsigned_to_nat(0u);
v___y_605_ = v___x_614_;
goto v___jp_604_;
}
v___jp_592_:
{
lean_object* v___x_596_; lean_object* v___x_598_; 
v___x_596_ = lean_nat_add(v___y_593_, v___y_595_);
lean_dec(v___y_595_);
lean_dec(v___y_593_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 4, v_impl_559_);
lean_ctor_set(v___x_588_, 3, v_r_583_);
lean_ctor_set(v___x_588_, 2, v_v_85_);
lean_ctor_set(v___x_588_, 1, v_k_84_);
lean_ctor_set(v___x_588_, 0, v___x_596_);
v___x_598_ = v___x_588_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_596_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_602_, 3, v_r_583_);
lean_ctor_set(v_reuseFailAlloc_602_, 4, v_impl_559_);
v___x_598_ = v_reuseFailAlloc_602_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
lean_object* v___x_600_; 
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 4, v___x_598_);
lean_ctor_set(v___x_576_, 3, v___y_594_);
lean_ctor_set(v___x_576_, 2, v_v_581_);
lean_ctor_set(v___x_576_, 1, v_k_580_);
lean_ctor_set(v___x_576_, 0, v___x_591_);
v___x_600_ = v___x_576_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_k_580_);
lean_ctor_set(v_reuseFailAlloc_601_, 2, v_v_581_);
lean_ctor_set(v_reuseFailAlloc_601_, 3, v___y_594_);
lean_ctor_set(v_reuseFailAlloc_601_, 4, v___x_598_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
v___jp_604_:
{
lean_object* v___x_606_; lean_object* v___x_608_; 
v___x_606_ = lean_nat_add(v___x_603_, v___y_605_);
lean_dec(v___y_605_);
lean_dec(v___x_603_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_582_);
lean_ctor_set(v___x_89_, 3, v_l_565_);
lean_ctor_set(v___x_89_, 2, v_v_564_);
lean_ctor_set(v___x_89_, 1, v_k_563_);
lean_ctor_set(v___x_89_, 0, v___x_606_);
v___x_608_ = v___x_89_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_606_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_k_563_);
lean_ctor_set(v_reuseFailAlloc_612_, 2, v_v_564_);
lean_ctor_set(v_reuseFailAlloc_612_, 3, v_l_565_);
lean_ctor_set(v_reuseFailAlloc_612_, 4, v_l_582_);
v___x_608_ = v_reuseFailAlloc_612_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_609_; 
v___x_609_ = lean_nat_add(v___x_560_, v_size_561_);
if (!lean_is_scalar(v_r_583_))
{
lean_object* v_size_610_; 
v_size_610_ = lean_ctor_get(v_r_583_, 0);
lean_inc(v_size_610_);
v___y_593_ = v___x_609_;
v___y_594_ = v___x_608_;
v___y_595_ = v_size_610_;
goto v___jp_592_;
}
else
{
lean_object* v___x_611_; 
v___x_611_ = lean_unsigned_to_nat(0u);
v___y_593_ = v___x_609_;
v___y_594_ = v___x_608_;
v___y_595_ = v___x_611_;
goto v___jp_592_;
}
}
}
}
}
else
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_621_ = lean_nat_add(v___x_560_, v_size_562_);
lean_dec(v_size_562_);
v___x_622_ = lean_nat_add(v___x_621_, v_size_561_);
lean_dec(v___x_621_);
v___x_623_ = lean_nat_add(v___x_560_, v_size_561_);
v___x_624_ = lean_nat_add(v___x_623_, v_size_579_);
lean_dec(v___x_623_);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 4, v_impl_559_);
lean_ctor_set(v___x_576_, 3, v_r_566_);
lean_ctor_set(v___x_576_, 2, v_v_85_);
lean_ctor_set(v___x_576_, 1, v_k_84_);
lean_ctor_set(v___x_576_, 0, v___x_624_);
v___x_626_ = v___x_576_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_630_, 3, v_r_566_);
lean_ctor_set(v_reuseFailAlloc_630_, 4, v_impl_559_);
v___x_626_ = v_reuseFailAlloc_630_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_628_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_626_);
lean_ctor_set(v___x_89_, 3, v_l_565_);
lean_ctor_set(v___x_89_, 2, v_v_564_);
lean_ctor_set(v___x_89_, 1, v_k_563_);
lean_ctor_set(v___x_89_, 0, v___x_622_);
v___x_628_ = v___x_89_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_k_563_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v_v_564_);
lean_ctor_set(v_reuseFailAlloc_629_, 3, v_l_565_);
lean_ctor_set(v_reuseFailAlloc_629_, 4, v___x_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
}
}
else
{
lean_object* v_size_637_; lean_object* v___x_638_; lean_object* v___x_640_; 
v_size_637_ = lean_ctor_get(v_impl_559_, 0);
v___x_638_ = lean_nat_add(v___x_560_, v_size_637_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_impl_559_);
lean_ctor_set(v___x_89_, 0, v___x_638_);
v___x_640_ = v___x_89_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v_impl_559_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
else
{
if (!lean_is_scalar(v_l_86_))
{
lean_object* v_l_642_; 
v_l_642_ = lean_ctor_get(v_l_86_, 3);
if (!lean_is_scalar(v_l_642_))
{
lean_object* v_r_643_; 
lean_inc_ref(v_l_642_);
v_r_643_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_643_);
if (!lean_is_scalar(v_r_643_))
{
lean_object* v_size_644_; lean_object* v_k_645_; lean_object* v_v_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_659_; 
v_size_644_ = lean_ctor_get(v_l_86_, 0);
v_k_645_ = lean_ctor_get(v_l_86_, 1);
v_v_646_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_659_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_659_ == 0)
{
lean_object* v_unused_660_; lean_object* v_unused_661_; 
v_unused_660_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_660_);
v_unused_661_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_661_);
v___x_648_ = v_l_86_;
v_isShared_649_ = v_isSharedCheck_659_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_v_646_);
lean_inc(v_k_645_);
lean_inc(v_size_644_);
lean_dec(v_l_86_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_659_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v_size_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_654_; 
v_size_650_ = lean_ctor_get(v_r_643_, 0);
v___x_651_ = lean_nat_add(v___x_560_, v_size_644_);
lean_dec(v_size_644_);
v___x_652_ = lean_nat_add(v___x_560_, v_size_650_);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 4, v_impl_559_);
lean_ctor_set(v___x_648_, 3, v_r_643_);
lean_ctor_set(v___x_648_, 2, v_v_85_);
lean_ctor_set(v___x_648_, 1, v_k_84_);
lean_ctor_set(v___x_648_, 0, v___x_652_);
v___x_654_ = v___x_648_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_652_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_658_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_658_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_658_, 4, v_impl_559_);
v___x_654_ = v_reuseFailAlloc_658_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
lean_object* v___x_656_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_654_);
lean_ctor_set(v___x_89_, 3, v_l_642_);
lean_ctor_set(v___x_89_, 2, v_v_646_);
lean_ctor_set(v___x_89_, 1, v_k_645_);
lean_ctor_set(v___x_89_, 0, v___x_651_);
v___x_656_ = v___x_89_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_651_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_657_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_657_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_657_, 4, v___x_654_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
}
}
else
{
lean_object* v_k_662_; lean_object* v_v_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_674_; 
v_k_662_ = lean_ctor_get(v_l_86_, 1);
v_v_663_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_674_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; lean_object* v_unused_676_; lean_object* v_unused_677_; 
v_unused_675_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_676_);
v_unused_677_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_677_);
v___x_665_ = v_l_86_;
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_v_663_);
lean_inc(v_k_662_);
lean_dec(v_l_86_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; lean_object* v___x_669_; 
v___x_667_ = lean_unsigned_to_nat(3u);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 3, v_r_643_);
lean_ctor_set(v___x_665_, 2, v_v_85_);
lean_ctor_set(v___x_665_, 1, v_k_84_);
lean_ctor_set(v___x_665_, 0, v___x_560_);
v___x_669_ = v___x_665_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_673_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_673_, 4, v_r_643_);
v___x_669_ = v_reuseFailAlloc_673_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
lean_object* v___x_671_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_669_);
lean_ctor_set(v___x_89_, 3, v_l_642_);
lean_ctor_set(v___x_89_, 2, v_v_663_);
lean_ctor_set(v___x_89_, 1, v_k_662_);
lean_ctor_set(v___x_89_, 0, v___x_667_);
v___x_671_ = v___x_89_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v___x_667_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_k_662_);
lean_ctor_set(v_reuseFailAlloc_672_, 2, v_v_663_);
lean_ctor_set(v_reuseFailAlloc_672_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_672_, 4, v___x_669_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
}
else
{
lean_object* v_r_678_; 
v_r_678_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_678_);
if (!lean_is_scalar(v_r_678_))
{
lean_object* v_k_679_; lean_object* v_v_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_703_; 
lean_inc(v_l_642_);
v_k_679_ = lean_ctor_get(v_l_86_, 1);
v_v_680_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_703_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; lean_object* v_unused_705_; lean_object* v_unused_706_; 
v_unused_704_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_704_);
v_unused_705_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_706_);
v___x_682_ = v_l_86_;
v_isShared_683_ = v_isSharedCheck_703_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_v_680_);
lean_inc(v_k_679_);
lean_dec(v_l_86_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_703_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v_k_684_; lean_object* v_v_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_699_; 
v_k_684_ = lean_ctor_get(v_r_678_, 1);
v_v_685_ = lean_ctor_get(v_r_678_, 2);
v_isSharedCheck_699_ = !lean_is_exclusive(v_r_678_);
if (v_isSharedCheck_699_ == 0)
{
lean_object* v_unused_700_; lean_object* v_unused_701_; lean_object* v_unused_702_; 
v_unused_700_ = lean_ctor_get(v_r_678_, 4);
lean_dec(v_unused_700_);
v_unused_701_ = lean_ctor_get(v_r_678_, 3);
lean_dec(v_unused_701_);
v_unused_702_ = lean_ctor_get(v_r_678_, 0);
lean_dec(v_unused_702_);
v___x_687_ = v_r_678_;
v_isShared_688_ = v_isSharedCheck_699_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_v_685_);
lean_inc(v_k_684_);
lean_dec(v_r_678_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_699_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_689_ = lean_unsigned_to_nat(3u);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 4, v_l_642_);
lean_ctor_set(v___x_687_, 3, v_l_642_);
lean_ctor_set(v___x_687_, 2, v_v_680_);
lean_ctor_set(v___x_687_, 1, v_k_679_);
lean_ctor_set(v___x_687_, 0, v___x_560_);
v___x_691_ = v___x_687_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_k_679_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_v_680_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_698_, 4, v_l_642_);
v___x_691_ = v_reuseFailAlloc_698_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
lean_object* v___x_693_; 
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 4, v_l_642_);
lean_ctor_set(v___x_682_, 2, v_v_85_);
lean_ctor_set(v___x_682_, 1, v_k_84_);
lean_ctor_set(v___x_682_, 0, v___x_560_);
v___x_693_ = v___x_682_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_697_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_697_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_697_, 4, v_l_642_);
v___x_693_ = v_reuseFailAlloc_697_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_693_);
lean_ctor_set(v___x_89_, 3, v___x_691_);
lean_ctor_set(v___x_89_, 2, v_v_685_);
lean_ctor_set(v___x_89_, 1, v_k_684_);
lean_ctor_set(v___x_89_, 0, v___x_689_);
v___x_695_ = v___x_89_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_k_684_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v_v_685_);
lean_ctor_set(v_reuseFailAlloc_696_, 3, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_696_, 4, v___x_693_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
}
}
else
{
lean_object* v___x_707_; lean_object* v___x_709_; 
v___x_707_ = lean_unsigned_to_nat(2u);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_678_);
lean_ctor_set(v___x_89_, 0, v___x_707_);
v___x_709_ = v___x_89_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v_r_678_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
}
else
{
lean_object* v___x_712_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_86_);
lean_ctor_set(v___x_89_, 0, v___x_560_);
v___x_712_ = v___x_89_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_713_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_713_, 4, v_l_86_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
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
return v_t_83_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg___boxed(lean_object* v_k_716_, lean_object* v_t_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_716_, v_t_717_);
lean_dec(v_k_716_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object* v_as_719_, size_t v_i_720_, size_t v_stop_721_, lean_object* v_b_722_){
_start:
{
uint8_t v___x_723_; 
v___x_723_ = lean_usize_dec_eq(v_i_720_, v_stop_721_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; lean_object* v___x_725_; size_t v___x_726_; size_t v___x_727_; 
v___x_724_ = lean_array_uget_borrowed(v_as_719_, v_i_720_);
v___x_725_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v___x_724_, v_b_722_);
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_add(v_i_720_, v___x_726_);
v_i_720_ = v___x_727_;
v_b_722_ = v___x_725_;
goto _start;
}
else
{
return v_b_722_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object* v_as_729_, lean_object* v_i_730_, lean_object* v_stop_731_, lean_object* v_b_732_){
_start:
{
size_t v_i_boxed_733_; size_t v_stop_boxed_734_; lean_object* v_res_735_; 
v_i_boxed_733_ = lean_unbox_usize(v_i_730_);
lean_dec(v_i_730_);
v_stop_boxed_734_ = lean_unbox_usize(v_stop_731_);
lean_dec(v_stop_731_);
v_res_735_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v_as_729_, v_i_boxed_733_, v_stop_boxed_734_, v_b_732_);
lean_dec_ref(v_as_729_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(lean_object* v_init_736_, lean_object* v_x_737_){
_start:
{
if (!lean_is_scalar(v_x_737_))
{
lean_object* v_k_738_; lean_object* v_l_739_; lean_object* v_r_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v_k_738_ = lean_ctor_get(v_x_737_, 1);
lean_inc(v_k_738_);
v_l_739_ = lean_ctor_get(v_x_737_, 3);
lean_inc(v_l_739_);
v_r_740_ = lean_ctor_get(v_x_737_, 4);
lean_inc(v_r_740_);
lean_dec_ref_known(v_x_737_, 5);
v___x_741_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_736_, v_l_739_);
v___x_742_ = lean_array_push(v___x_741_, v_k_738_);
v_init_736_ = v___x_742_;
v_x_737_ = v_r_740_;
goto _start;
}
else
{
return v_init_736_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(lean_object* v_as_744_, size_t v_lo_745_, size_t v_hi_746_, size_t v_i_747_, size_t v_k_748_){
_start:
{
lean_object* v___y_750_; uint8_t v___x_762_; 
v___x_762_ = lean_usize_dec_lt(v_k_748_, v_hi_746_);
if (v___x_762_ == 0)
{
uint8_t v___x_763_; 
v___x_763_ = lean_usize_dec_eq(v_lo_745_, v_hi_746_);
if (v___x_763_ == 0)
{
lean_object* v_as_764_; uint8_t v___x_765_; 
v_as_764_ = lean_array_uswap(v_as_744_, v_i_747_, v_hi_746_);
v___x_765_ = lean_usize_dec_le(v_hi_746_, v_i_747_);
if (v___x_765_ == 0)
{
lean_object* v___x_766_; size_t v___x_767_; size_t v___x_768_; 
v___x_766_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_764_, v_lo_745_, v_i_747_, v_lo_745_, v_lo_745_);
v___x_767_ = ((size_t)1ULL);
v___x_768_ = lean_usize_add(v_i_747_, v___x_767_);
v_as_744_ = v___x_766_;
v_lo_745_ = v___x_768_;
v_i_747_ = v___x_768_;
v_k_748_ = v___x_768_;
goto _start;
}
else
{
return v_as_764_;
}
}
else
{
return v_as_744_;
}
}
else
{
uint8_t v___x_770_; 
v___x_770_ = lean_usize_dec_eq(v_k_748_, v_lo_745_);
if (v___x_770_ == 0)
{
v___y_750_ = v_as_744_;
goto v___jp_749_;
}
else
{
size_t v___x_771_; size_t v___x_772_; size_t v___x_773_; size_t v_mid_774_; lean_object* v___y_776_; lean_object* v___y_782_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_771_ = lean_usize_sub(v_hi_746_, v_lo_745_);
v___x_772_ = ((size_t)1ULL);
v___x_773_ = lean_usize_shift_right(v___x_771_, v___x_772_);
v_mid_774_ = lean_usize_add(v_lo_745_, v___x_773_);
v___x_787_ = lean_array_uget_borrowed(v_as_744_, v_mid_774_);
v___x_788_ = lean_array_uget_borrowed(v_as_744_, v_lo_745_);
v___x_789_ = l_Lean_Name_lt(v___x_787_, v___x_788_);
if (v___x_789_ == 0)
{
v___y_782_ = v_as_744_;
goto v___jp_781_;
}
else
{
lean_object* v___x_790_; 
v___x_790_ = lean_array_uswap(v_as_744_, v_lo_745_, v_mid_774_);
v___y_782_ = v___x_790_;
goto v___jp_781_;
}
v___jp_775_:
{
lean_object* v___x_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_777_ = lean_array_uget_borrowed(v___y_776_, v_mid_774_);
v___x_778_ = lean_array_uget_borrowed(v___y_776_, v_hi_746_);
v___x_779_ = l_Lean_Name_lt(v___x_777_, v___x_778_);
if (v___x_779_ == 0)
{
v___y_750_ = v___y_776_;
goto v___jp_749_;
}
else
{
lean_object* v___x_780_; 
v___x_780_ = lean_array_uswap(v___y_776_, v_mid_774_, v_hi_746_);
v___y_750_ = v___x_780_;
goto v___jp_749_;
}
}
v___jp_781_:
{
lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_783_ = lean_array_uget_borrowed(v___y_782_, v_hi_746_);
v___x_784_ = lean_array_uget_borrowed(v___y_782_, v_lo_745_);
v___x_785_ = l_Lean_Name_lt(v___x_783_, v___x_784_);
if (v___x_785_ == 0)
{
v___y_776_ = v___y_782_;
goto v___jp_775_;
}
else
{
lean_object* v___x_786_; 
v___x_786_ = lean_array_uswap(v___y_782_, v_lo_745_, v_hi_746_);
v___y_776_ = v___x_786_;
goto v___jp_775_;
}
}
}
}
v___jp_749_:
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_751_ = lean_array_uget_borrowed(v___y_750_, v_k_748_);
v___x_752_ = lean_array_uget_borrowed(v___y_750_, v_hi_746_);
v___x_753_ = l_Lean_Name_lt(v___x_751_, v___x_752_);
if (v___x_753_ == 0)
{
size_t v___x_754_; size_t v___x_755_; 
v___x_754_ = ((size_t)1ULL);
v___x_755_ = lean_usize_add(v_k_748_, v___x_754_);
v_as_744_ = v___y_750_;
v_k_748_ = v___x_755_;
goto _start;
}
else
{
lean_object* v___x_757_; size_t v___x_758_; size_t v___x_759_; size_t v___x_760_; 
v___x_757_ = lean_array_uswap(v___y_750_, v_i_747_, v_k_748_);
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_add(v_i_747_, v___x_758_);
v___x_760_ = lean_usize_add(v_k_748_, v___x_758_);
v_as_744_ = v___x_757_;
v_i_747_ = v___x_759_;
v_k_748_ = v___x_760_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg___boxed(lean_object* v_as_791_, lean_object* v_lo_792_, lean_object* v_hi_793_, lean_object* v_i_794_, lean_object* v_k_795_){
_start:
{
size_t v_lo_boxed_796_; size_t v_hi_boxed_797_; size_t v_i_boxed_798_; size_t v_k_boxed_799_; lean_object* v_res_800_; 
v_lo_boxed_796_ = lean_unbox_usize(v_lo_792_);
lean_dec(v_lo_792_);
v_hi_boxed_797_ = lean_unbox_usize(v_hi_793_);
lean_dec(v_hi_793_);
v_i_boxed_798_ = lean_unbox_usize(v_i_794_);
lean_dec(v_i_794_);
v_k_boxed_799_ = lean_unbox_usize(v_k_795_);
lean_dec(v_k_795_);
v_res_800_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_791_, v_lo_boxed_796_, v_hi_boxed_797_, v_i_boxed_798_, v_k_boxed_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object* v_as_802_, size_t v_i_803_, size_t v_stop_804_, lean_object* v_b_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
uint8_t v___x_808_; 
v___x_808_ = lean_usize_dec_eq(v_i_803_, v_stop_804_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_fst_811_; lean_object* v_snd_812_; size_t v___x_813_; size_t v___x_814_; 
v___x_809_ = lean_array_uget_borrowed(v_as_802_, v_i_803_);
lean_inc(v___x_809_);
v___x_810_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v___x_809_, v___y_806_, v___y_807_);
v_fst_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_fst_811_);
v_snd_812_ = lean_ctor_get(v___x_810_, 1);
lean_inc(v_snd_812_);
lean_dec_ref(v___x_810_);
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_803_, v___x_813_);
v_i_803_ = v___x_814_;
v_b_805_ = v_fst_811_;
v___y_807_ = v_snd_812_;
goto _start;
}
else
{
lean_object* v___x_816_; 
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v_b_805_);
lean_ctor_set(v___x_816_, 1, v___y_807_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object* v_e_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v___x_820_ = l_Lean_Expr_getUsedConstants(v_e_817_);
v___x_821_ = lean_unsigned_to_nat(0u);
v___x_822_ = lean_array_get_size(v___x_820_);
v___x_823_ = lean_box(0);
v___x_824_ = lean_nat_dec_lt(v___x_821_, v___x_822_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; 
lean_dec_ref(v___x_820_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_823_);
lean_ctor_set(v___x_825_, 1, v___y_819_);
return v___x_825_;
}
else
{
size_t v___x_826_; size_t v___x_827_; lean_object* v___x_828_; 
v___x_826_ = ((size_t)0ULL);
v___x_827_ = lean_usize_of_nat(v___x_822_);
v___x_828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v___x_820_, v___x_826_, v___x_827_, v___x_823_, v___y_818_, v___y_819_);
lean_dec_ref(v___x_820_);
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object* v_c_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v___y_833_; lean_object* v_env_836_; uint8_t v_localOnly_837_; lean_object* v_seen_838_; lean_object* v_axioms_839_; lean_object* v_unresolved_840_; lean_object* v_index_841_; lean_object* v_stack_842_; lean_object* v_lowlink_843_; lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v_seen_847_; lean_object* v_index_848_; lean_object* v_stack_849_; lean_object* v_lowlink_850_; lean_object* v___x_859_; 
v_env_836_ = lean_ctor_get(v_a_830_, 0);
v_localOnly_837_ = lean_ctor_get_uint8(v_a_830_, sizeof(void*)*1);
v_seen_838_ = lean_ctor_get(v_a_831_, 0);
v_axioms_839_ = lean_ctor_get(v_a_831_, 1);
v_unresolved_840_ = lean_ctor_get(v_a_831_, 2);
v_index_841_ = lean_ctor_get(v_a_831_, 3);
v_stack_842_ = lean_ctor_get(v_a_831_, 4);
v_lowlink_843_ = lean_ctor_get(v_a_831_, 5);
v___x_859_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_838_, v_c_829_);
if (lean_obj_tag(v___x_859_) == 1)
{
lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_879_; 
lean_inc(v_lowlink_843_);
lean_inc_ref(v_stack_842_);
lean_inc(v_index_841_);
lean_inc(v_unresolved_840_);
lean_inc(v_axioms_839_);
lean_inc(v_seen_838_);
lean_dec(v_c_829_);
v_isSharedCheck_879_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; lean_object* v_unused_881_; lean_object* v_unused_882_; lean_object* v_unused_883_; lean_object* v_unused_884_; lean_object* v_unused_885_; 
v_unused_880_ = lean_ctor_get(v_a_831_, 5);
lean_dec(v_unused_880_);
v_unused_881_ = lean_ctor_get(v_a_831_, 4);
lean_dec(v_unused_881_);
v_unused_882_ = lean_ctor_get(v_a_831_, 3);
lean_dec(v_unused_882_);
v_unused_883_ = lean_ctor_get(v_a_831_, 2);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_a_831_, 1);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_a_831_, 0);
lean_dec(v_unused_885_);
v___x_861_ = v_a_831_;
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
else
{
lean_dec(v_a_831_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v_val_863_; lean_object* v_axioms_864_; lean_object* v_unresolved_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_878_; 
v_val_863_ = lean_ctor_get(v___x_859_, 0);
lean_inc(v_val_863_);
lean_dec_ref_known(v___x_859_, 1);
v_axioms_864_ = lean_ctor_get(v_val_863_, 0);
v_unresolved_865_ = lean_ctor_get(v_val_863_, 1);
v_isSharedCheck_878_ = !lean_is_exclusive(v_val_863_);
if (v_isSharedCheck_878_ == 0)
{
v___x_867_ = v_val_863_;
v_isShared_868_ = v_isSharedCheck_878_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_unresolved_865_);
lean_inc(v_axioms_864_);
lean_dec(v_val_863_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_878_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
v___x_869_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_839_, v_axioms_864_);
lean_dec_ref(v_axioms_864_);
v___x_870_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_840_, v_unresolved_865_);
lean_dec_ref(v_unresolved_865_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 2, v___x_870_);
lean_ctor_set(v___x_861_, 1, v___x_869_);
v___x_872_ = v___x_861_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_seen_838_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_877_, 2, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_877_, 3, v_index_841_);
lean_ctor_set(v_reuseFailAlloc_877_, 4, v_stack_842_);
lean_ctor_set(v_reuseFailAlloc_877_, 5, v_lowlink_843_);
v___x_872_ = v_reuseFailAlloc_877_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = lean_box(0);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 1, v___x_872_);
lean_ctor_set(v___x_867_, 0, v___x_873_);
v___x_875_ = v___x_867_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_872_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
}
}
else
{
lean_object* v___x_886_; 
lean_dec(v___x_859_);
v___x_886_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_index_841_, v_c_829_);
if (lean_obj_tag(v___x_886_) == 1)
{
lean_object* v_val_887_; uint8_t v___x_888_; 
lean_dec(v_c_829_);
v_val_887_ = lean_ctor_get(v___x_886_, 0);
lean_inc(v_val_887_);
lean_dec_ref_known(v___x_886_, 1);
v___x_888_ = lean_nat_dec_le(v_lowlink_843_, v_val_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_895_; 
lean_inc_ref(v_stack_842_);
lean_inc(v_index_841_);
lean_inc(v_unresolved_840_);
lean_inc(v_axioms_839_);
lean_inc(v_seen_838_);
v_isSharedCheck_895_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_895_ == 0)
{
lean_object* v_unused_896_; lean_object* v_unused_897_; lean_object* v_unused_898_; lean_object* v_unused_899_; lean_object* v_unused_900_; lean_object* v_unused_901_; 
v_unused_896_ = lean_ctor_get(v_a_831_, 5);
lean_dec(v_unused_896_);
v_unused_897_ = lean_ctor_get(v_a_831_, 4);
lean_dec(v_unused_897_);
v_unused_898_ = lean_ctor_get(v_a_831_, 3);
lean_dec(v_unused_898_);
v_unused_899_ = lean_ctor_get(v_a_831_, 2);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_a_831_, 1);
lean_dec(v_unused_900_);
v_unused_901_ = lean_ctor_get(v_a_831_, 0);
lean_dec(v_unused_901_);
v___x_890_ = v_a_831_;
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
else
{
lean_dec(v_a_831_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_893_; 
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 5, v_val_887_);
v___x_893_ = v___x_890_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_seen_838_);
lean_ctor_set(v_reuseFailAlloc_894_, 1, v_axioms_839_);
lean_ctor_set(v_reuseFailAlloc_894_, 2, v_unresolved_840_);
lean_ctor_set(v_reuseFailAlloc_894_, 3, v_index_841_);
lean_ctor_set(v_reuseFailAlloc_894_, 4, v_stack_842_);
lean_ctor_set(v_reuseFailAlloc_894_, 5, v_val_887_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
v___y_833_ = v___x_893_;
goto v___jp_832_;
}
}
}
else
{
lean_dec(v_val_887_);
v___y_833_ = v_a_831_;
goto v___jp_832_;
}
}
else
{
lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_1160_; 
lean_inc(v_lowlink_843_);
lean_inc_ref(v_stack_842_);
lean_inc(v_index_841_);
lean_inc(v_unresolved_840_);
lean_inc(v_axioms_839_);
lean_inc(v_seen_838_);
lean_dec(v___x_886_);
v_isSharedCheck_1160_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_1160_ == 0)
{
lean_object* v_unused_1161_; lean_object* v_unused_1162_; lean_object* v_unused_1163_; lean_object* v_unused_1164_; lean_object* v_unused_1165_; lean_object* v_unused_1166_; 
v_unused_1161_ = lean_ctor_get(v_a_831_, 5);
lean_dec(v_unused_1161_);
v_unused_1162_ = lean_ctor_get(v_a_831_, 4);
lean_dec(v_unused_1162_);
v_unused_1163_ = lean_ctor_get(v_a_831_, 3);
lean_dec(v_unused_1163_);
v_unused_1164_ = lean_ctor_get(v_a_831_, 2);
lean_dec(v_unused_1164_);
v_unused_1165_ = lean_ctor_get(v_a_831_, 1);
lean_dec(v_unused_1165_);
v_unused_1166_ = lean_ctor_get(v_a_831_, 0);
lean_dec(v_unused_1166_);
v___x_903_ = v_a_831_;
v_isShared_904_ = v_isSharedCheck_1160_;
goto v_resetjp_902_;
}
else
{
lean_dec(v_a_831_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_1160_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_905_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_957_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___y_1001_; lean_object* v___y_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1083_; lean_object* v_seen_1084_; lean_object* v_axioms_1085_; lean_object* v_unresolved_1086_; lean_object* v_index_1087_; lean_object* v_stack_1088_; lean_object* v_lowlink_1089_; lean_object* v___y_1093_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1104_; 
v___x_905_ = lean_array_get_size(v_stack_842_);
v___x_1100_ = l_Lean_NameSet_empty;
lean_inc_n(v_c_829_, 2);
v___x_1101_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_c_829_, v___x_905_, v_index_841_);
v___x_1102_ = lean_array_push(v_stack_842_, v_c_829_);
lean_inc_ref(v___x_1102_);
lean_inc(v___x_1101_);
lean_inc(v_seen_838_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 5, v___x_905_);
lean_ctor_set(v___x_903_, 4, v___x_1102_);
lean_ctor_set(v___x_903_, 3, v___x_1101_);
lean_ctor_set(v___x_903_, 2, v___x_1100_);
lean_ctor_set(v___x_903_, 1, v___x_1100_);
v___x_1104_ = v___x_903_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_seen_838_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v___x_1100_);
lean_ctor_set(v_reuseFailAlloc_1159_, 2, v___x_1100_);
lean_ctor_set(v_reuseFailAlloc_1159_, 3, v___x_1101_);
lean_ctor_set(v_reuseFailAlloc_1159_, 4, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1159_, 5, v___x_905_);
v___x_1104_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1103_;
}
v___jp_906_:
{
lean_object* v___x_915_; 
lean_dec(v___y_912_);
lean_dec(v___y_911_);
v___x_915_ = l_Array_shrink___redArg(v___y_913_, v___x_905_);
v___y_845_ = v___y_908_;
v___y_846_ = v___y_910_;
v_seen_847_ = v___y_907_;
v_index_848_ = v___y_914_;
v_stack_849_ = v___x_915_;
v_lowlink_850_ = v___y_909_;
goto v___jp_844_;
}
v___jp_916_:
{
uint8_t v___x_928_; 
v___x_928_ = lean_nat_dec_lt(v___y_917_, v___y_918_);
lean_dec(v___y_917_);
if (v___x_928_ == 0)
{
lean_dec_ref(v___y_923_);
lean_dec(v___y_918_);
v___y_907_ = v___y_927_;
v___y_908_ = v___y_919_;
v___y_909_ = v___y_920_;
v___y_910_ = v___y_922_;
v___y_911_ = v___y_924_;
v___y_912_ = v___y_926_;
v___y_913_ = v___y_925_;
v___y_914_ = v___y_921_;
goto v___jp_906_;
}
else
{
size_t v___x_929_; size_t v___x_930_; lean_object* v___x_931_; 
v___x_929_ = ((size_t)0ULL);
v___x_930_ = lean_usize_of_nat(v___y_918_);
lean_dec(v___y_918_);
v___x_931_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v___y_923_, v___x_929_, v___x_930_, v___y_921_);
lean_dec_ref(v___y_923_);
v___y_907_ = v___y_927_;
v___y_908_ = v___y_919_;
v___y_909_ = v___y_920_;
v___y_910_ = v___y_922_;
v___y_911_ = v___y_924_;
v___y_912_ = v___y_926_;
v___y_913_ = v___y_925_;
v___y_914_ = v___x_931_;
goto v___jp_906_;
}
}
v___jp_932_:
{
uint8_t v___x_943_; 
v___x_943_ = lean_nat_dec_eq(v___y_936_, v___x_905_);
if (v___x_943_ == 0)
{
lean_object* v_seen_944_; lean_object* v_index_945_; lean_object* v_stack_946_; lean_object* v_lowlink_947_; 
lean_dec_ref(v___y_941_);
lean_dec(v___y_940_);
lean_dec(v___y_939_);
lean_dec(v___y_937_);
lean_dec(v___y_936_);
lean_dec(v___y_934_);
lean_dec(v___y_933_);
v_seen_944_ = lean_ctor_get(v___y_938_, 0);
lean_inc(v_seen_944_);
v_index_945_ = lean_ctor_get(v___y_938_, 3);
lean_inc(v_index_945_);
v_stack_946_ = lean_ctor_get(v___y_938_, 4);
lean_inc_ref(v_stack_946_);
v_lowlink_947_ = lean_ctor_get(v___y_938_, 5);
lean_inc(v_lowlink_947_);
lean_dec_ref(v___y_938_);
v___y_845_ = v___y_935_;
v___y_846_ = v___y_942_;
v_seen_847_ = v_seen_944_;
v_index_848_ = v_index_945_;
v_stack_849_ = v_stack_946_;
v_lowlink_850_ = v_lowlink_947_;
goto v___jp_844_;
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
lean_dec_ref(v___y_938_);
v___x_948_ = lean_array_get_size(v___y_941_);
v___x_949_ = l_Array_extract___redArg(v___y_941_, v___x_905_, v___x_948_);
v___x_950_ = lean_array_get_size(v___x_949_);
v___x_951_ = lean_nat_dec_lt(v___y_933_, v___x_950_);
if (v___x_951_ == 0)
{
v___y_917_ = v___y_933_;
v___y_918_ = v___x_950_;
v___y_919_ = v___y_935_;
v___y_920_ = v___y_936_;
v___y_921_ = v___y_937_;
v___y_922_ = v___y_942_;
v___y_923_ = v___x_949_;
v___y_924_ = v___y_939_;
v___y_925_ = v___y_941_;
v___y_926_ = v___y_940_;
v___y_927_ = v___y_934_;
goto v___jp_916_;
}
else
{
lean_object* v___x_952_; size_t v___x_953_; size_t v___x_954_; lean_object* v___x_955_; 
lean_inc_ref(v___y_942_);
lean_inc_ref(v___y_935_);
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v___y_935_);
lean_ctor_set(v___x_952_, 1, v___y_942_);
v___x_953_ = ((size_t)0ULL);
v___x_954_ = lean_usize_of_nat(v___x_950_);
v___x_955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(v___x_952_, v___x_949_, v___x_953_, v___x_954_, v___y_934_);
v___y_917_ = v___y_933_;
v___y_918_ = v___x_950_;
v___y_919_ = v___y_935_;
v___y_920_ = v___y_936_;
v___y_921_ = v___y_937_;
v___y_922_ = v___y_942_;
v___y_923_ = v___x_949_;
v___y_924_ = v___y_939_;
v___y_925_ = v___y_941_;
v___y_926_ = v___y_940_;
v___y_927_ = v___x_955_;
goto v___jp_916_;
}
}
}
v___jp_956_:
{
size_t v___x_971_; lean_object* v___x_972_; uint8_t v___x_973_; 
v___x_971_ = lean_usize_of_nat(v___y_958_);
v___x_972_ = lean_usize_to_nat(v___x_971_);
v___x_973_ = lean_nat_dec_eq(v___x_972_, v___y_958_);
lean_dec(v___x_972_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; 
lean_inc_ref(v___y_957_);
v___x_974_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_957_, v___y_958_, v___y_961_, v___y_963_, v___y_970_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_970_);
lean_dec(v___y_958_);
v___y_933_ = v___y_966_;
v___y_934_ = v___y_959_;
v___y_935_ = v___y_960_;
v___y_936_ = v___y_967_;
v___y_937_ = v___y_962_;
v___y_938_ = v___y_968_;
v___y_939_ = v___y_964_;
v___y_940_ = v___y_969_;
v___y_941_ = v___y_965_;
v___y_942_ = v___x_974_;
goto v___jp_932_;
}
else
{
size_t v_lo_975_; size_t v_hi_976_; lean_object* v___x_977_; 
lean_dec(v___y_958_);
v_lo_975_ = lean_usize_of_nat(v___y_963_);
lean_dec(v___y_963_);
v_hi_976_ = lean_usize_of_nat(v___y_970_);
lean_dec(v___y_970_);
v___x_977_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_961_, v_lo_975_, v_hi_976_, v_lo_975_, v_lo_975_);
v___y_933_ = v___y_966_;
v___y_934_ = v___y_959_;
v___y_935_ = v___y_960_;
v___y_936_ = v___y_967_;
v___y_937_ = v___y_962_;
v___y_938_ = v___y_968_;
v___y_939_ = v___y_964_;
v___y_940_ = v___y_969_;
v___y_941_ = v___y_965_;
v___y_942_ = v___x_977_;
goto v___jp_932_;
}
}
v___jp_978_:
{
uint8_t v___x_993_; 
v___x_993_ = lean_nat_dec_le(v___y_992_, v___y_987_);
if (v___x_993_ == 0)
{
lean_dec(v___y_987_);
lean_inc(v___y_992_);
v___y_957_ = v___y_979_;
v___y_958_ = v___y_980_;
v___y_959_ = v___y_981_;
v___y_960_ = v___y_982_;
v___y_961_ = v___y_983_;
v___y_962_ = v___y_984_;
v___y_963_ = v___y_992_;
v___y_964_ = v___y_985_;
v___y_965_ = v___y_986_;
v___y_966_ = v___y_988_;
v___y_967_ = v___y_989_;
v___y_968_ = v___y_990_;
v___y_969_ = v___y_991_;
v___y_970_ = v___y_992_;
goto v___jp_956_;
}
else
{
v___y_957_ = v___y_979_;
v___y_958_ = v___y_980_;
v___y_959_ = v___y_981_;
v___y_960_ = v___y_982_;
v___y_961_ = v___y_983_;
v___y_962_ = v___y_984_;
v___y_963_ = v___y_992_;
v___y_964_ = v___y_985_;
v___y_965_ = v___y_986_;
v___y_966_ = v___y_988_;
v___y_967_ = v___y_989_;
v___y_968_ = v___y_990_;
v___y_969_ = v___y_991_;
v___y_970_ = v___y_987_;
goto v___jp_956_;
}
}
v___jp_994_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1007_ = lean_mk_empty_array_with_capacity(v___y_1006_);
lean_dec(v___y_1006_);
lean_inc(v___y_1003_);
v___x_1008_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1007_, v___y_1003_);
v___x_1009_ = lean_array_get_size(v___x_1008_);
v___x_1010_ = lean_nat_dec_eq(v___x_1009_, v___y_996_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1011_ = lean_nat_sub(v___x_1009_, v___y_1000_);
v___x_1012_ = lean_nat_dec_le(v___y_996_, v___x_1011_);
if (v___x_1012_ == 0)
{
lean_inc(v___x_1011_);
v___y_979_ = v___y_995_;
v___y_980_ = v___x_1009_;
v___y_981_ = v___y_997_;
v___y_982_ = v___y_998_;
v___y_983_ = v___x_1008_;
v___y_984_ = v___y_1001_;
v___y_985_ = v___y_1003_;
v___y_986_ = v___y_1005_;
v___y_987_ = v___x_1011_;
v___y_988_ = v___y_996_;
v___y_989_ = v___y_999_;
v___y_990_ = v___y_1002_;
v___y_991_ = v___y_1004_;
v___y_992_ = v___x_1011_;
goto v___jp_978_;
}
else
{
lean_inc(v___y_996_);
v___y_979_ = v___y_995_;
v___y_980_ = v___x_1009_;
v___y_981_ = v___y_997_;
v___y_982_ = v___y_998_;
v___y_983_ = v___x_1008_;
v___y_984_ = v___y_1001_;
v___y_985_ = v___y_1003_;
v___y_986_ = v___y_1005_;
v___y_987_ = v___x_1011_;
v___y_988_ = v___y_996_;
v___y_989_ = v___y_999_;
v___y_990_ = v___y_1002_;
v___y_991_ = v___y_1004_;
v___y_992_ = v___y_996_;
goto v___jp_978_;
}
}
else
{
v___y_933_ = v___y_996_;
v___y_934_ = v___y_997_;
v___y_935_ = v___y_998_;
v___y_936_ = v___y_999_;
v___y_937_ = v___y_1001_;
v___y_938_ = v___y_1002_;
v___y_939_ = v___y_1003_;
v___y_940_ = v___y_1004_;
v___y_941_ = v___y_1005_;
v___y_942_ = v___x_1008_;
goto v___jp_932_;
}
}
v___jp_1013_:
{
if (!lean_is_scalar(v___y_1021_))
{
lean_object* v_size_1025_; 
v_size_1025_ = lean_ctor_get(v___y_1021_, 0);
lean_inc(v_size_1025_);
v___y_995_ = v___y_1014_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1024_;
v___y_999_ = v___y_1017_;
v___y_1000_ = v___y_1018_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1020_;
v___y_1003_ = v___y_1021_;
v___y_1004_ = v___y_1023_;
v___y_1005_ = v___y_1022_;
v___y_1006_ = v_size_1025_;
goto v___jp_994_;
}
else
{
lean_inc(v___y_1015_);
v___y_995_ = v___y_1014_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1024_;
v___y_999_ = v___y_1017_;
v___y_1000_ = v___y_1018_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1020_;
v___y_1003_ = v___y_1021_;
v___y_1004_ = v___y_1023_;
v___y_1005_ = v___y_1022_;
v___y_1006_ = v___y_1015_;
goto v___jp_994_;
}
}
v___jp_1026_:
{
size_t v___x_1041_; lean_object* v___x_1042_; uint8_t v___x_1043_; 
v___x_1041_ = lean_usize_of_nat(v___y_1037_);
v___x_1042_ = lean_usize_to_nat(v___x_1041_);
v___x_1043_ = lean_nat_dec_eq(v___x_1042_, v___y_1037_);
lean_dec(v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
lean_inc_ref(v___y_1027_);
v___x_1044_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_1027_, v___y_1037_, v___y_1030_, v___y_1036_, v___y_1040_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1040_);
lean_dec(v___y_1037_);
v___y_1014_ = v___y_1027_;
v___y_1015_ = v___y_1033_;
v___y_1016_ = v___y_1028_;
v___y_1017_ = v___y_1034_;
v___y_1018_ = v___y_1035_;
v___y_1019_ = v___y_1029_;
v___y_1020_ = v___y_1038_;
v___y_1021_ = v___y_1031_;
v___y_1022_ = v___y_1032_;
v___y_1023_ = v___y_1039_;
v___y_1024_ = v___x_1044_;
goto v___jp_1013_;
}
else
{
size_t v_lo_1045_; size_t v_hi_1046_; lean_object* v___x_1047_; 
lean_dec(v___y_1037_);
v_lo_1045_ = lean_usize_of_nat(v___y_1036_);
lean_dec(v___y_1036_);
v_hi_1046_ = lean_usize_of_nat(v___y_1040_);
lean_dec(v___y_1040_);
v___x_1047_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_1030_, v_lo_1045_, v_hi_1046_, v_lo_1045_, v_lo_1045_);
v___y_1014_ = v___y_1027_;
v___y_1015_ = v___y_1033_;
v___y_1016_ = v___y_1028_;
v___y_1017_ = v___y_1034_;
v___y_1018_ = v___y_1035_;
v___y_1019_ = v___y_1029_;
v___y_1020_ = v___y_1038_;
v___y_1021_ = v___y_1031_;
v___y_1022_ = v___y_1032_;
v___y_1023_ = v___y_1039_;
v___y_1024_ = v___x_1047_;
goto v___jp_1013_;
}
}
v___jp_1048_:
{
uint8_t v___x_1063_; 
v___x_1063_ = lean_nat_dec_le(v___y_1062_, v___y_1060_);
if (v___x_1063_ == 0)
{
lean_dec(v___y_1060_);
lean_inc(v___y_1062_);
v___y_1027_ = v___y_1049_;
v___y_1028_ = v___y_1050_;
v___y_1029_ = v___y_1051_;
v___y_1030_ = v___y_1052_;
v___y_1031_ = v___y_1053_;
v___y_1032_ = v___y_1054_;
v___y_1033_ = v___y_1055_;
v___y_1034_ = v___y_1056_;
v___y_1035_ = v___y_1057_;
v___y_1036_ = v___y_1062_;
v___y_1037_ = v___y_1058_;
v___y_1038_ = v___y_1059_;
v___y_1039_ = v___y_1061_;
v___y_1040_ = v___y_1062_;
goto v___jp_1026_;
}
else
{
v___y_1027_ = v___y_1049_;
v___y_1028_ = v___y_1050_;
v___y_1029_ = v___y_1051_;
v___y_1030_ = v___y_1052_;
v___y_1031_ = v___y_1053_;
v___y_1032_ = v___y_1054_;
v___y_1033_ = v___y_1055_;
v___y_1034_ = v___y_1056_;
v___y_1035_ = v___y_1057_;
v___y_1036_ = v___y_1062_;
v___y_1037_ = v___y_1058_;
v___y_1038_ = v___y_1059_;
v___y_1039_ = v___y_1061_;
v___y_1040_ = v___y_1060_;
goto v___jp_1026_;
}
}
v___jp_1064_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1073_ = lean_mk_empty_array_with_capacity(v___y_1072_);
lean_dec(v___y_1072_);
lean_inc(v___y_1071_);
v___x_1074_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1073_, v___y_1071_);
v___x_1075_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0));
v___x_1076_ = lean_unsigned_to_nat(0u);
v___x_1077_ = lean_unsigned_to_nat(1u);
v___x_1078_ = lean_array_get_size(v___x_1074_);
v___x_1079_ = lean_nat_dec_eq(v___x_1078_, v___x_1076_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = lean_nat_sub(v___x_1078_, v___x_1077_);
v___x_1081_ = lean_nat_dec_le(v___x_1076_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_inc(v___x_1080_);
v___y_1049_ = v___x_1075_;
v___y_1050_ = v___y_1065_;
v___y_1051_ = v___y_1067_;
v___y_1052_ = v___x_1074_;
v___y_1053_ = v___y_1069_;
v___y_1054_ = v___y_1070_;
v___y_1055_ = v___x_1076_;
v___y_1056_ = v___y_1066_;
v___y_1057_ = v___x_1077_;
v___y_1058_ = v___x_1078_;
v___y_1059_ = v___y_1068_;
v___y_1060_ = v___x_1080_;
v___y_1061_ = v___y_1071_;
v___y_1062_ = v___x_1080_;
goto v___jp_1048_;
}
else
{
v___y_1049_ = v___x_1075_;
v___y_1050_ = v___y_1065_;
v___y_1051_ = v___y_1067_;
v___y_1052_ = v___x_1074_;
v___y_1053_ = v___y_1069_;
v___y_1054_ = v___y_1070_;
v___y_1055_ = v___x_1076_;
v___y_1056_ = v___y_1066_;
v___y_1057_ = v___x_1077_;
v___y_1058_ = v___x_1078_;
v___y_1059_ = v___y_1068_;
v___y_1060_ = v___x_1080_;
v___y_1061_ = v___y_1071_;
v___y_1062_ = v___x_1076_;
goto v___jp_1048_;
}
}
else
{
v___y_1014_ = v___x_1075_;
v___y_1015_ = v___x_1076_;
v___y_1016_ = v___y_1065_;
v___y_1017_ = v___y_1066_;
v___y_1018_ = v___x_1077_;
v___y_1019_ = v___y_1067_;
v___y_1020_ = v___y_1068_;
v___y_1021_ = v___y_1069_;
v___y_1022_ = v___y_1070_;
v___y_1023_ = v___y_1071_;
v___y_1024_ = v___x_1074_;
goto v___jp_1013_;
}
}
v___jp_1082_:
{
if (!lean_is_scalar(v_axioms_1085_))
{
lean_object* v_size_1090_; 
v_size_1090_ = lean_ctor_get(v_axioms_1085_, 0);
lean_inc(v_size_1090_);
v___y_1065_ = v_seen_1084_;
v___y_1066_ = v_lowlink_1089_;
v___y_1067_ = v_index_1087_;
v___y_1068_ = v___y_1083_;
v___y_1069_ = v_unresolved_1086_;
v___y_1070_ = v_stack_1088_;
v___y_1071_ = v_axioms_1085_;
v___y_1072_ = v_size_1090_;
goto v___jp_1064_;
}
else
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_unsigned_to_nat(0u);
v___y_1065_ = v_seen_1084_;
v___y_1066_ = v_lowlink_1089_;
v___y_1067_ = v_index_1087_;
v___y_1068_ = v___y_1083_;
v___y_1069_ = v_unresolved_1086_;
v___y_1070_ = v_stack_1088_;
v___y_1071_ = v_axioms_1085_;
v___y_1072_ = v___x_1091_;
goto v___jp_1064_;
}
}
v___jp_1092_:
{
lean_object* v_seen_1094_; lean_object* v_axioms_1095_; lean_object* v_unresolved_1096_; lean_object* v_index_1097_; lean_object* v_stack_1098_; lean_object* v_lowlink_1099_; 
v_seen_1094_ = lean_ctor_get(v___y_1093_, 0);
lean_inc(v_seen_1094_);
v_axioms_1095_ = lean_ctor_get(v___y_1093_, 1);
lean_inc(v_axioms_1095_);
v_unresolved_1096_ = lean_ctor_get(v___y_1093_, 2);
lean_inc(v_unresolved_1096_);
v_index_1097_ = lean_ctor_get(v___y_1093_, 3);
lean_inc(v_index_1097_);
v_stack_1098_ = lean_ctor_get(v___y_1093_, 4);
lean_inc_ref(v_stack_1098_);
v_lowlink_1099_ = lean_ctor_get(v___y_1093_, 5);
lean_inc(v_lowlink_1099_);
v___y_1083_ = v___y_1093_;
v_seen_1084_ = v_seen_1094_;
v_axioms_1085_ = v_axioms_1095_;
v_unresolved_1086_ = v_unresolved_1096_;
v_index_1087_ = v_index_1097_;
v_stack_1088_ = v_stack_1098_;
v_lowlink_1089_ = v_lowlink_1099_;
goto v___jp_1082_;
}
v_reusejp_1103_:
{
lean_object* v_checked_1105_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1115_; lean_object* v___y_1119_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v_checked_1105_ = lean_ctor_get(v_env_836_, 2);
lean_inc_ref(v_checked_1105_);
v___x_1122_ = lean_task_get_own(v_checked_1105_);
v___x_1123_ = lean_environment_find(v___x_1122_, v_c_829_);
lean_dec(v___x_1122_);
if (v_localOnly_837_ == 0)
{
goto v___jp_1124_;
}
else
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_836_, v_c_829_);
if (!lean_is_scalar(v___x_1157_))
{
lean_dec_ref_known(v___x_1157_, 1);
if (lean_obj_tag(v___x_1123_) == 1)
{
lean_object* v_val_1158_; 
v_val_1158_ = lean_ctor_get(v___x_1123_, 0);
if (lean_obj_tag(v_val_1158_) == 0)
{
goto v___jp_1124_;
}
else
{
lean_dec_ref_known(v___x_1123_, 1);
lean_dec(v_c_829_);
v___y_1083_ = v___x_1104_;
v_seen_1084_ = v_seen_838_;
v_axioms_1085_ = v___x_1100_;
v_unresolved_1086_ = v___x_1100_;
v_index_1087_ = v___x_1101_;
v_stack_1088_ = v___x_1102_;
v_lowlink_1089_ = v___x_905_;
goto v___jp_1082_;
}
}
else
{
lean_dec(v___x_1123_);
lean_dec(v_c_829_);
v___y_1083_ = v___x_1104_;
v_seen_1084_ = v_seen_838_;
v_axioms_1085_ = v___x_1100_;
v_unresolved_1086_ = v___x_1100_;
v_index_1087_ = v___x_1101_;
v_stack_1088_ = v___x_1102_;
v_lowlink_1089_ = v___x_905_;
goto v___jp_1082_;
}
}
else
{
goto v___jp_1124_;
}
}
v___jp_1106_:
{
lean_object* v_toConstantVal_1110_; lean_object* v_type_1111_; lean_object* v___x_1112_; lean_object* v_snd_1113_; 
v_toConstantVal_1110_ = lean_ctor_get(v___y_1107_, 0);
lean_inc_ref(v_toConstantVal_1110_);
lean_dec_ref(v___y_1107_);
v_type_1111_ = lean_ctor_get(v_toConstantVal_1110_, 2);
lean_inc_ref(v_type_1111_);
lean_dec_ref(v_toConstantVal_1110_);
v___x_1112_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1111_, v___y_1108_, v___y_1109_);
v_snd_1113_ = lean_ctor_get(v___x_1112_, 1);
lean_inc(v_snd_1113_);
lean_dec_ref(v___x_1112_);
v___y_1093_ = v_snd_1113_;
goto v___jp_1092_;
}
v___jp_1114_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = l_Lean_NameSet_insert(v___x_1100_, v_c_829_);
v___x_1117_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1117_, 0, v_seen_838_);
lean_ctor_set(v___x_1117_, 1, v___x_1100_);
lean_ctor_set(v___x_1117_, 2, v___x_1116_);
lean_ctor_set(v___x_1117_, 3, v___x_1101_);
lean_ctor_set(v___x_1117_, 4, v___x_1102_);
lean_ctor_set(v___x_1117_, 5, v___x_905_);
v___y_1107_ = v___y_1115_;
v___y_1108_ = v_a_830_;
v___y_1109_ = v___x_1117_;
goto v___jp_1106_;
}
v___jp_1118_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = l_Lean_NameSet_insert(v___x_1100_, v_c_829_);
v___x_1121_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1121_, 0, v_seen_838_);
lean_ctor_set(v___x_1121_, 1, v___x_1120_);
lean_ctor_set(v___x_1121_, 2, v___x_1100_);
lean_ctor_set(v___x_1121_, 3, v___x_1101_);
lean_ctor_set(v___x_1121_, 4, v___x_1102_);
lean_ctor_set(v___x_1121_, 5, v___x_905_);
v___y_1107_ = v___y_1119_;
v___y_1108_ = v_a_830_;
v___y_1109_ = v___x_1121_;
goto v___jp_1106_;
}
v___jp_1124_:
{
if (!lean_is_scalar(v___x_1123_))
{
lean_object* v_val_1125_; 
v_val_1125_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_val_1125_);
lean_dec_ref_known(v___x_1123_, 1);
switch(lean_obj_tag(v_val_1125_))
{
case 0:
{
lean_object* v_val_1126_; lean_object* v___x_1127_; 
lean_dec_ref(v___x_1104_);
v_val_1126_ = lean_ctor_get(v_val_1125_, 0);
lean_inc_ref(v_val_1126_);
lean_dec_ref_known(v_val_1125_, 1);
v___x_1127_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_836_, v_c_829_);
if (!lean_is_scalar(v___x_1127_))
{
lean_object* v___x_1128_; 
lean_dec_ref_known(v___x_1127_, 1);
lean_inc(v_c_829_);
lean_inc_ref(v_env_836_);
v___x_1128_ = l_Lean_getOriginalConstKind_x3f(v_env_836_, v_c_829_);
if (lean_obj_tag(v___x_1128_) == 1)
{
lean_object* v_val_1129_; uint8_t v___x_1130_; 
v_val_1129_ = lean_ctor_get(v___x_1128_, 0);
lean_inc(v_val_1129_);
lean_dec_ref_known(v___x_1128_, 1);
v___x_1130_ = lean_unbox(v_val_1129_);
lean_dec(v_val_1129_);
if (v___x_1130_ == 2)
{
v___y_1119_ = v_val_1126_;
goto v___jp_1118_;
}
else
{
v___y_1115_ = v_val_1126_;
goto v___jp_1114_;
}
}
else
{
lean_dec(v___x_1128_);
v___y_1115_ = v_val_1126_;
goto v___jp_1114_;
}
}
else
{
v___y_1119_ = v_val_1126_;
goto v___jp_1118_;
}
}
case 4:
{
lean_dec_ref_known(v_val_1125_, 1);
lean_dec(v_c_829_);
v___y_1083_ = v___x_1104_;
v_seen_1084_ = v_seen_838_;
v_axioms_1085_ = v___x_1100_;
v_unresolved_1086_ = v___x_1100_;
v_index_1087_ = v___x_1101_;
v_stack_1088_ = v___x_1102_;
v_lowlink_1089_ = v___x_905_;
goto v___jp_1082_;
}
case 5:
{
lean_object* v_val_1131_; lean_object* v_toConstantVal_1132_; lean_object* v_ctors_1133_; lean_object* v_type_1134_; lean_object* v___x_1135_; lean_object* v_snd_1136_; lean_object* v___x_1137_; lean_object* v_snd_1138_; 
lean_dec_ref(v___x_1102_);
lean_dec(v___x_1101_);
lean_dec(v_seen_838_);
lean_dec(v_c_829_);
v_val_1131_ = lean_ctor_get(v_val_1125_, 0);
lean_inc_ref(v_val_1131_);
lean_dec_ref_known(v_val_1125_, 1);
v_toConstantVal_1132_ = lean_ctor_get(v_val_1131_, 0);
lean_inc_ref(v_toConstantVal_1132_);
v_ctors_1133_ = lean_ctor_get(v_val_1131_, 4);
lean_inc(v_ctors_1133_);
lean_dec_ref(v_val_1131_);
v_type_1134_ = lean_ctor_get(v_toConstantVal_1132_, 2);
lean_inc_ref(v_type_1134_);
lean_dec_ref(v_toConstantVal_1132_);
v___x_1135_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1134_, v_a_830_, v___x_1104_);
v_snd_1136_ = lean_ctor_get(v___x_1135_, 1);
lean_inc(v_snd_1136_);
lean_dec_ref(v___x_1135_);
v___x_1137_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_ctors_1133_, v_a_830_, v_snd_1136_);
v_snd_1138_ = lean_ctor_get(v___x_1137_, 1);
lean_inc(v_snd_1138_);
lean_dec_ref(v___x_1137_);
v___y_1093_ = v_snd_1138_;
goto v___jp_1092_;
}
case 6:
{
lean_object* v_val_1139_; lean_object* v_toConstantVal_1140_; lean_object* v_type_1141_; lean_object* v___x_1142_; lean_object* v_snd_1143_; 
lean_dec_ref(v___x_1102_);
lean_dec(v___x_1101_);
lean_dec(v_seen_838_);
lean_dec(v_c_829_);
v_val_1139_ = lean_ctor_get(v_val_1125_, 0);
lean_inc_ref(v_val_1139_);
lean_dec_ref_known(v_val_1125_, 1);
v_toConstantVal_1140_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_toConstantVal_1140_);
lean_dec_ref(v_val_1139_);
v_type_1141_ = lean_ctor_get(v_toConstantVal_1140_, 2);
lean_inc_ref(v_type_1141_);
lean_dec_ref(v_toConstantVal_1140_);
v___x_1142_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1141_, v_a_830_, v___x_1104_);
v_snd_1143_ = lean_ctor_get(v___x_1142_, 1);
lean_inc(v_snd_1143_);
lean_dec_ref(v___x_1142_);
v___y_1093_ = v_snd_1143_;
goto v___jp_1092_;
}
case 7:
{
lean_object* v_val_1144_; lean_object* v_toConstantVal_1145_; lean_object* v_type_1146_; lean_object* v___x_1147_; lean_object* v_snd_1148_; 
lean_dec_ref(v___x_1102_);
lean_dec(v___x_1101_);
lean_dec(v_seen_838_);
lean_dec(v_c_829_);
v_val_1144_ = lean_ctor_get(v_val_1125_, 0);
lean_inc_ref(v_val_1144_);
lean_dec_ref_known(v_val_1125_, 1);
v_toConstantVal_1145_ = lean_ctor_get(v_val_1144_, 0);
lean_inc_ref(v_toConstantVal_1145_);
lean_dec_ref(v_val_1144_);
v_type_1146_ = lean_ctor_get(v_toConstantVal_1145_, 2);
lean_inc_ref(v_type_1146_);
lean_dec_ref(v_toConstantVal_1145_);
v___x_1147_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1146_, v_a_830_, v___x_1104_);
v_snd_1148_ = lean_ctor_get(v___x_1147_, 1);
lean_inc(v_snd_1148_);
lean_dec_ref(v___x_1147_);
v___y_1093_ = v_snd_1148_;
goto v___jp_1092_;
}
default: 
{
lean_object* v_val_1149_; lean_object* v_toConstantVal_1150_; lean_object* v_value_1151_; lean_object* v_type_1152_; lean_object* v___x_1153_; lean_object* v_snd_1154_; lean_object* v___x_1155_; lean_object* v_snd_1156_; 
lean_dec_ref(v___x_1102_);
lean_dec(v___x_1101_);
lean_dec(v_seen_838_);
lean_dec(v_c_829_);
v_val_1149_ = lean_ctor_get(v_val_1125_, 0);
lean_inc_ref(v_val_1149_);
lean_dec(v_val_1125_);
v_toConstantVal_1150_ = lean_ctor_get(v_val_1149_, 0);
lean_inc_ref(v_toConstantVal_1150_);
v_value_1151_ = lean_ctor_get(v_val_1149_, 1);
lean_inc_ref(v_value_1151_);
lean_dec_ref(v_val_1149_);
v_type_1152_ = lean_ctor_get(v_toConstantVal_1150_, 2);
lean_inc_ref(v_type_1152_);
lean_dec_ref(v_toConstantVal_1150_);
v___x_1153_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1152_, v_a_830_, v___x_1104_);
v_snd_1154_ = lean_ctor_get(v___x_1153_, 1);
lean_inc(v_snd_1154_);
lean_dec_ref(v___x_1153_);
v___x_1155_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_value_1151_, v_a_830_, v_snd_1154_);
v_snd_1156_ = lean_ctor_get(v___x_1155_, 1);
lean_inc(v_snd_1156_);
lean_dec_ref(v___x_1155_);
v___y_1093_ = v_snd_1156_;
goto v___jp_1092_;
}
}
}
else
{
lean_dec(v_c_829_);
v___y_1083_ = v___x_1104_;
v_seen_1084_ = v_seen_838_;
v_axioms_1085_ = v___x_1100_;
v_unresolved_1086_ = v___x_1100_;
v_index_1087_ = v___x_1101_;
v_stack_1088_ = v___x_1102_;
v_lowlink_1089_ = v___x_905_;
goto v___jp_1082_;
}
}
}
}
}
}
v___jp_832_:
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = lean_box(0);
v___x_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
lean_ctor_set(v___x_835_, 1, v___y_833_);
return v___x_835_;
}
v___jp_844_:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_851_ = lean_box(0);
v___x_852_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_839_, v___y_845_);
lean_dec_ref(v___y_845_);
v___x_853_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_840_, v___y_846_);
lean_dec_ref(v___y_846_);
v___x_854_ = lean_nat_dec_le(v_lowlink_843_, v_lowlink_850_);
if (v___x_854_ == 0)
{
lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec(v_lowlink_843_);
v___x_855_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_855_, 0, v_seen_847_);
lean_ctor_set(v___x_855_, 1, v___x_852_);
lean_ctor_set(v___x_855_, 2, v___x_853_);
lean_ctor_set(v___x_855_, 3, v_index_848_);
lean_ctor_set(v___x_855_, 4, v_stack_849_);
lean_ctor_set(v___x_855_, 5, v_lowlink_850_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v___x_851_);
lean_ctor_set(v___x_856_, 1, v___x_855_);
return v___x_856_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec(v_lowlink_850_);
v___x_857_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_857_, 0, v_seen_847_);
lean_ctor_set(v___x_857_, 1, v___x_852_);
lean_ctor_set(v___x_857_, 2, v___x_853_);
lean_ctor_set(v___x_857_, 3, v_index_848_);
lean_ctor_set(v___x_857_, 4, v_stack_849_);
lean_ctor_set(v___x_857_, 5, v_lowlink_843_);
v___x_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_858_, 0, v___x_851_);
lean_ctor_set(v___x_858_, 1, v___x_857_);
return v___x_858_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(lean_object* v_as_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
if (!lean_is_scalar(v_as_1167_))
{
lean_object* v_head_1172_; lean_object* v_tail_1173_; lean_object* v___x_1174_; lean_object* v_snd_1175_; 
v_head_1172_ = lean_ctor_get(v_as_1167_, 0);
lean_inc(v_head_1172_);
v_tail_1173_ = lean_ctor_get(v_as_1167_, 1);
lean_inc(v_tail_1173_);
lean_dec_ref_known(v_as_1167_, 2);
v___x_1174_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_head_1172_, v___y_1168_, v___y_1169_);
v_snd_1175_ = lean_ctor_get(v___x_1174_, 1);
lean_inc(v_snd_1175_);
lean_dec_ref(v___x_1174_);
v_as_1167_ = v_tail_1173_;
v___y_1169_ = v_snd_1175_;
goto _start;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_box(0);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___y_1169_);
return v___x_1171_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6___boxed(lean_object* v_as_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_as_1177_, v___y_1178_, v___y_1179_);
lean_dec_ref(v___y_1178_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object* v_as_1181_, lean_object* v_i_1182_, lean_object* v_stop_1183_, lean_object* v_b_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
size_t v_i_boxed_1187_; size_t v_stop_boxed_1188_; lean_object* v_res_1189_; 
v_i_boxed_1187_ = lean_unbox_usize(v_i_1182_);
lean_dec(v_i_1182_);
v_stop_boxed_1188_ = lean_unbox_usize(v_stop_1183_);
lean_dec(v_stop_1183_);
v_res_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v_as_1181_, v_i_boxed_1187_, v_stop_boxed_1188_, v_b_1184_, v___y_1185_, v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec_ref(v_as_1181_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object* v_e_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_e_1190_, v___y_1191_, v___y_1192_);
lean_dec_ref(v___y_1191_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object* v_c_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1194_, v_a_1195_, v_a_1196_);
lean_dec_ref(v_a_1195_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object* v_00_u03b2_1198_, lean_object* v_k_1199_, lean_object* v_t_1200_, lean_object* v_h_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_1199_, v_t_1200_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___boxed(lean_object* v_00_u03b2_1203_, lean_object* v_k_1204_, lean_object* v_t_1205_, lean_object* v_h_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(v_00_u03b2_1203_, v_k_1204_, v_t_1205_, v_h_1206_);
lean_dec(v_k_1204_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object* v_init_1208_, lean_object* v_t_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_1208_, v_t_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(lean_object* v_n_1211_, lean_object* v_as_1212_, size_t v_lo_1213_, size_t v_hi_1214_, size_t v_i_1215_, size_t v_k_1216_, lean_object* v_hli_1217_, lean_object* v_hik_1218_, lean_object* v_hkh_1219_, lean_object* v_hhn_1220_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_1212_, v_lo_1213_, v_hi_1214_, v_i_1215_, v_k_1216_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___boxed(lean_object* v_n_1222_, lean_object* v_as_1223_, lean_object* v_lo_1224_, lean_object* v_hi_1225_, lean_object* v_i_1226_, lean_object* v_k_1227_, lean_object* v_hli_1228_, lean_object* v_hik_1229_, lean_object* v_hkh_1230_, lean_object* v_hhn_1231_){
_start:
{
size_t v_lo_boxed_1232_; size_t v_hi_boxed_1233_; size_t v_i_boxed_1234_; size_t v_k_boxed_1235_; lean_object* v_res_1236_; 
v_lo_boxed_1232_ = lean_unbox_usize(v_lo_1224_);
lean_dec(v_lo_1224_);
v_hi_boxed_1233_ = lean_unbox_usize(v_hi_1225_);
lean_dec(v_hi_1225_);
v_i_boxed_1234_ = lean_unbox_usize(v_i_1226_);
lean_dec(v_i_1226_);
v_k_boxed_1235_ = lean_unbox_usize(v_k_1227_);
lean_dec(v_k_1227_);
v_res_1236_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(v_n_1222_, v_as_1223_, v_lo_boxed_1232_, v_hi_boxed_1233_, v_i_boxed_1234_, v_k_boxed_1235_, v_hli_1228_, v_hik_1229_, v_hkh_1230_, v_hhn_1231_);
lean_dec(v_n_1222_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(lean_object* v_msg_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v___f_1247_; lean_object* v___f_1248_; lean_object* v___f_1249_; lean_object* v___f_1250_; lean_object* v___f_1251_; lean_object* v___f_1252_; lean_object* v___f_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___f_1257_; lean_object* v___f_1258_; lean_object* v___f_1259_; lean_object* v___f_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___f_1269_; lean_object* v___x_483__overap_1270_; lean_object* v___x_1271_; 
v___f_1247_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_1248_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_1249_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_1250_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_1251_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_1252_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_1253_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___f_1247_);
lean_ctor_set(v___x_1254_, 1, v___f_1248_);
v___x_1255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1254_);
lean_ctor_set(v___x_1255_, 1, v___f_1249_);
lean_ctor_set(v___x_1255_, 2, v___f_1250_);
lean_ctor_set(v___x_1255_, 3, v___f_1251_);
lean_ctor_set(v___x_1255_, 4, v___f_1252_);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v___f_1253_);
lean_inc_ref_n(v___x_1256_, 6);
v___f_1257_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1257_, 0, v___x_1256_);
v___f_1258_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1258_, 0, v___x_1256_);
v___f_1259_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1259_, 0, v___x_1256_);
v___f_1260_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1260_, 0, v___x_1256_);
v___x_1261_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1261_, 0, lean_box(0));
lean_closure_set(v___x_1261_, 1, lean_box(0));
lean_closure_set(v___x_1261_, 2, v___x_1256_);
v___x_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
lean_ctor_set(v___x_1262_, 1, v___f_1257_);
v___x_1263_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1263_, 0, lean_box(0));
lean_closure_set(v___x_1263_, 1, lean_box(0));
lean_closure_set(v___x_1263_, 2, v___x_1256_);
v___x_1264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1262_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
lean_ctor_set(v___x_1264_, 2, v___f_1258_);
lean_ctor_set(v___x_1264_, 3, v___f_1259_);
lean_ctor_set(v___x_1264_, 4, v___f_1260_);
v___x_1265_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1265_, 0, lean_box(0));
lean_closure_set(v___x_1265_, 1, lean_box(0));
lean_closure_set(v___x_1265_, 2, v___x_1256_);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1264_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default));
v___x_1268_ = l_instInhabitedOfMonad___redArg(v___x_1266_, v___x_1267_);
v___f_1269_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1269_, 0, v___x_1268_);
v___x_483__overap_1270_ = lean_panic_fn_borrowed(v___f_1269_, v_msg_1244_);
lean_dec_ref(v___f_1269_);
lean_inc_ref(v___y_1245_);
v___x_1271_ = lean_apply_2(v___x_483__overap_1270_, v___y_1245_, v___y_1246_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___boxed(lean_object* v_msg_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v_msg_1272_, v___y_1273_, v___y_1274_);
lean_dec_ref(v___y_1273_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(lean_object* v_c_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v___x_1283_; lean_object* v_snd_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1306_; 
lean_inc(v_c_1280_);
v___x_1283_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1280_, v_a_1281_, v_a_1282_);
v_snd_1284_ = lean_ctor_get(v___x_1283_, 1);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1283_);
if (v_isSharedCheck_1306_ == 0)
{
lean_object* v_unused_1307_; 
v_unused_1307_ = lean_ctor_get(v___x_1283_, 0);
lean_dec(v_unused_1307_);
v___x_1286_ = v___x_1283_;
v_isShared_1287_ = v_isSharedCheck_1306_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_snd_1284_);
lean_dec(v___x_1283_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1306_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v_seen_1288_; lean_object* v___x_1289_; 
v_seen_1288_ = lean_ctor_get(v_snd_1284_, 0);
v___x_1289_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_1288_, v_c_1280_);
if (lean_obj_tag(v___x_1289_) == 1)
{
lean_object* v_val_1290_; lean_object* v___x_1292_; 
lean_dec(v_c_1280_);
v_val_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc(v_val_1290_);
lean_dec_ref_known(v___x_1289_, 1);
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 0, v_val_1290_);
v___x_1292_ = v___x_1286_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_val_1290_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v_snd_1284_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
else
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_dec(v___x_1289_);
lean_del_object(v___x_1286_);
v___x_1294_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0));
v___x_1295_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1));
v___x_1296_ = lean_unsigned_to_nat(141u);
v___x_1297_ = lean_unsigned_to_nat(39u);
v___x_1298_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2));
v___x_1299_ = 1;
v___x_1300_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1280_, v___x_1299_);
v___x_1301_ = lean_string_append(v___x_1298_, v___x_1300_);
lean_dec_ref(v___x_1300_);
v___x_1302_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3));
v___x_1303_ = lean_string_append(v___x_1301_, v___x_1302_);
v___x_1304_ = l_mkPanicMessageWithDecl(v___x_1294_, v___x_1295_, v___x_1296_, v___x_1297_, v___x_1303_);
lean_dec_ref(v___x_1303_);
v___x_1305_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v___x_1304_, v_a_1281_, v_snd_1284_);
return v___x_1305_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object* v_c_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_c_1308_, v_a_1309_, v_a_1310_);
lean_dec_ref(v_a_1309_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0(lean_object* v_constName_1312_, uint8_t v_localOnly_1313_, lean_object* v_toPure_1314_, lean_object* v_____do__lift_1315_){
_start:
{
uint8_t v___x_1316_; lean_object* v_env_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1316_ = 0;
v_env_1317_ = l_Lean_Environment_setExporting(v_____do__lift_1315_, v___x_1316_);
v___x_1318_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed), 3, 1);
lean_closure_set(v___x_1318_, 0, v_constName_1312_);
v___x_1319_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_1317_, v___x_1318_, v_localOnly_1313_);
v___x_1320_ = lean_apply_2(v_toPure_1314_, lean_box(0), v___x_1319_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0___boxed(lean_object* v_constName_1321_, lean_object* v_localOnly_1322_, lean_object* v_toPure_1323_, lean_object* v_____do__lift_1324_){
_start:
{
uint8_t v_localOnly_boxed_1325_; lean_object* v_res_1326_; 
v_localOnly_boxed_1325_ = lean_unbox(v_localOnly_1322_);
v_res_1326_ = l_Lean_collectAxiomsCore___redArg___lam__0(v_constName_1321_, v_localOnly_boxed_1325_, v_toPure_1323_, v_____do__lift_1324_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg(lean_object* v_inst_1327_, lean_object* v_inst_1328_, lean_object* v_constName_1329_, uint8_t v_localOnly_1330_){
_start:
{
lean_object* v_toApplicative_1331_; lean_object* v_toBind_1332_; lean_object* v_getEnv_1333_; lean_object* v_toPure_1334_; lean_object* v___x_1335_; lean_object* v___f_1336_; lean_object* v___x_1337_; 
v_toApplicative_1331_ = lean_ctor_get(v_inst_1327_, 0);
lean_inc_ref(v_toApplicative_1331_);
v_toBind_1332_ = lean_ctor_get(v_inst_1327_, 1);
lean_inc(v_toBind_1332_);
lean_dec_ref(v_inst_1327_);
v_getEnv_1333_ = lean_ctor_get(v_inst_1328_, 0);
lean_inc(v_getEnv_1333_);
lean_dec_ref(v_inst_1328_);
v_toPure_1334_ = lean_ctor_get(v_toApplicative_1331_, 1);
lean_inc(v_toPure_1334_);
lean_dec_ref(v_toApplicative_1331_);
v___x_1335_ = lean_box(v_localOnly_1330_);
v___f_1336_ = lean_alloc_closure((void*)(l_Lean_collectAxiomsCore___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1336_, 0, v_constName_1329_);
lean_closure_set(v___f_1336_, 1, v___x_1335_);
lean_closure_set(v___f_1336_, 2, v_toPure_1334_);
v___x_1337_ = lean_apply_4(v_toBind_1332_, lean_box(0), lean_box(0), v_getEnv_1333_, v___f_1336_);
return v___x_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___boxed(lean_object* v_inst_1338_, lean_object* v_inst_1339_, lean_object* v_constName_1340_, lean_object* v_localOnly_1341_){
_start:
{
uint8_t v_localOnly_boxed_1342_; lean_object* v_res_1343_; 
v_localOnly_boxed_1342_ = lean_unbox(v_localOnly_1341_);
v_res_1343_ = l_Lean_collectAxiomsCore___redArg(v_inst_1338_, v_inst_1339_, v_constName_1340_, v_localOnly_boxed_1342_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore(lean_object* v_m_1344_, lean_object* v_inst_1345_, lean_object* v_inst_1346_, lean_object* v_constName_1347_, uint8_t v_localOnly_1348_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_collectAxiomsCore___redArg(v_inst_1345_, v_inst_1346_, v_constName_1347_, v_localOnly_1348_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___boxed(lean_object* v_m_1350_, lean_object* v_inst_1351_, lean_object* v_inst_1352_, lean_object* v_constName_1353_, lean_object* v_localOnly_1354_){
_start:
{
uint8_t v_localOnly_boxed_1355_; lean_object* v_res_1356_; 
v_localOnly_boxed_1355_ = lean_unbox(v_localOnly_1354_);
v_res_1356_ = l_Lean_collectAxiomsCore(v_m_1350_, v_inst_1351_, v_inst_1352_, v_constName_1353_, v_localOnly_boxed_1355_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(size_t v_sz_1357_, size_t v_i_1358_, lean_object* v_bs_1359_){
_start:
{
uint8_t v___x_1360_; 
v___x_1360_ = lean_usize_dec_lt(v_i_1358_, v_sz_1357_);
if (v___x_1360_ == 0)
{
return v_bs_1359_;
}
else
{
lean_object* v_v_1361_; lean_object* v___x_1362_; lean_object* v_bs_x27_1363_; lean_object* v___x_1364_; size_t v___x_1365_; size_t v___x_1366_; lean_object* v___x_1367_; 
v_v_1361_ = lean_array_uget(v_bs_1359_, v_i_1358_);
v___x_1362_ = lean_unsigned_to_nat(0u);
v_bs_x27_1363_ = lean_array_uset(v_bs_1359_, v_i_1358_, v___x_1362_);
v___x_1364_ = l_Lean_instToJsonImport_toJson(v_v_1361_);
v___x_1365_ = ((size_t)1ULL);
v___x_1366_ = lean_usize_add(v_i_1358_, v___x_1365_);
v___x_1367_ = lean_array_uset(v_bs_x27_1363_, v_i_1358_, v___x_1364_);
v_i_1358_ = v___x_1366_;
v_bs_1359_ = v___x_1367_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1369_, lean_object* v_i_1370_, lean_object* v_bs_1371_){
_start:
{
size_t v_sz_boxed_1372_; size_t v_i_boxed_1373_; lean_object* v_res_1374_; 
v_sz_boxed_1372_ = lean_unbox_usize(v_sz_1369_);
lean_dec(v_sz_1369_);
v_i_boxed_1373_ = lean_unbox_usize(v_i_1370_);
lean_dec(v_i_1370_);
v_res_1374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_boxed_1372_, v_i_boxed_1373_, v_bs_1371_);
return v_res_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(lean_object* v_a_1375_){
_start:
{
size_t v_sz_1376_; size_t v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v_sz_1376_ = lean_array_size(v_a_1375_);
v___x_1377_ = ((size_t)0ULL);
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_1376_, v___x_1377_, v_a_1375_);
v___x_1379_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
return v___x_1379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(size_t v_sz_1380_, size_t v_i_1381_, lean_object* v_bs_1382_){
_start:
{
uint8_t v___x_1383_; 
v___x_1383_ = lean_usize_dec_lt(v_i_1381_, v_sz_1380_);
if (v___x_1383_ == 0)
{
return v_bs_1382_;
}
else
{
lean_object* v_v_1384_; lean_object* v___x_1385_; lean_object* v_bs_x27_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; size_t v___x_1389_; size_t v___x_1390_; lean_object* v___x_1391_; 
v_v_1384_ = lean_array_uget(v_bs_1382_, v_i_1381_);
v___x_1385_ = lean_unsigned_to_nat(0u);
v_bs_x27_1386_ = lean_array_uset(v_bs_1382_, v_i_1381_, v___x_1385_);
v___x_1387_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1384_, v___x_1383_);
v___x_1388_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
v___x_1389_ = ((size_t)1ULL);
v___x_1390_ = lean_usize_add(v_i_1381_, v___x_1389_);
v___x_1391_ = lean_array_uset(v_bs_x27_1386_, v_i_1381_, v___x_1388_);
v_i_1381_ = v___x_1390_;
v_bs_1382_ = v___x_1391_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4___boxed(lean_object* v_sz_1393_, lean_object* v_i_1394_, lean_object* v_bs_1395_){
_start:
{
size_t v_sz_boxed_1396_; size_t v_i_boxed_1397_; lean_object* v_res_1398_; 
v_sz_boxed_1396_ = lean_unbox_usize(v_sz_1393_);
lean_dec(v_sz_1393_);
v_i_boxed_1397_ = lean_unbox_usize(v_i_1394_);
lean_dec(v_i_1394_);
v_res_1398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_boxed_1396_, v_i_boxed_1397_, v_bs_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(lean_object* v_a_1399_){
_start:
{
size_t v_sz_1400_; size_t v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v_sz_1400_ = lean_array_size(v_a_1399_);
v___x_1401_ = ((size_t)0ULL);
v___x_1402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_1400_, v___x_1401_, v_a_1399_);
v___x_1403_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(lean_object* v_a_1404_, lean_object* v_a_1405_){
_start:
{
if (!lean_is_scalar(v_a_1404_))
{
lean_object* v_head_1407_; lean_object* v_tail_1408_; lean_object* v___x_1409_; 
v_head_1407_ = lean_ctor_get(v_a_1404_, 0);
lean_inc(v_head_1407_);
v_tail_1408_ = lean_ctor_get(v_a_1404_, 1);
lean_inc(v_tail_1408_);
lean_dec_ref_known(v_a_1404_, 2);
v___x_1409_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1405_, v_head_1407_);
v_a_1404_ = v_tail_1408_;
v_a_1405_ = v___x_1409_;
goto _start;
}
else
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_array_to_list(v_a_1405_);
return v___x_1406_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(size_t v_sz_1411_, size_t v_i_1412_, lean_object* v_bs_1413_){
_start:
{
uint8_t v___x_1414_; 
v___x_1414_ = lean_usize_dec_lt(v_i_1412_, v_sz_1411_);
if (v___x_1414_ == 0)
{
return v_bs_1413_;
}
else
{
lean_object* v_v_1415_; lean_object* v___x_1416_; lean_object* v_bs_x27_1417_; lean_object* v___x_1418_; size_t v___x_1419_; size_t v___x_1420_; lean_object* v___x_1421_; 
v_v_1415_ = lean_array_uget(v_bs_1413_, v_i_1412_);
v___x_1416_ = lean_unsigned_to_nat(0u);
v_bs_x27_1417_ = lean_array_uset(v_bs_1413_, v_i_1412_, v___x_1416_);
v___x_1418_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1418_, 0, v_v_1415_);
v___x_1419_ = ((size_t)1ULL);
v___x_1420_ = lean_usize_add(v_i_1412_, v___x_1419_);
v___x_1421_ = lean_array_uset(v_bs_x27_1417_, v_i_1412_, v___x_1418_);
v_i_1412_ = v___x_1420_;
v_bs_1413_ = v___x_1421_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1423_, lean_object* v_i_1424_, lean_object* v_bs_1425_){
_start:
{
size_t v_sz_boxed_1426_; size_t v_i_boxed_1427_; lean_object* v_res_1428_; 
v_sz_boxed_1426_ = lean_unbox_usize(v_sz_1423_);
lean_dec(v_sz_1423_);
v_i_boxed_1427_ = lean_unbox_usize(v_i_1424_);
lean_dec(v_i_1424_);
v_res_1428_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_boxed_1426_, v_i_boxed_1427_, v_bs_1425_);
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(lean_object* v_a_1429_){
_start:
{
size_t v_sz_1430_; size_t v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v_sz_1430_ = lean_array_size(v_a_1429_);
v___x_1431_ = ((size_t)0ULL);
v___x_1432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_1430_, v___x_1431_, v_a_1429_);
v___x_1433_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson(lean_object* v_x_1439_){
_start:
{
lean_object* v_imports_1440_; lean_object* v_searchPath_1441_; lean_object* v_consts_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v_imports_1440_ = lean_ctor_get(v_x_1439_, 0);
lean_inc_ref(v_imports_1440_);
v_searchPath_1441_ = lean_ctor_get(v_x_1439_, 1);
lean_inc_ref(v_searchPath_1441_);
v_consts_1442_ = lean_ctor_get(v_x_1439_, 2);
lean_inc_ref(v_consts_1442_);
lean_dec_ref(v_x_1439_);
v___x_1443_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
v___x_1444_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(v_imports_1440_);
v___x_1445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = lean_box(0);
v___x_1447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1445_);
lean_ctor_set(v___x_1447_, 1, v___x_1446_);
v___x_1448_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
v___x_1449_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(v_searchPath_1441_);
v___x_1450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
v___x_1451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v___x_1446_);
v___x_1452_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_1453_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(v_consts_1442_);
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1452_);
lean_ctor_set(v___x_1454_, 1, v___x_1453_);
v___x_1455_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
lean_ctor_set(v___x_1455_, 1, v___x_1446_);
v___x_1456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v___x_1446_);
v___x_1457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1451_);
lean_ctor_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1447_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3));
v___x_1460_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(v___x_1458_, v___x_1459_);
v___x_1461_ = l_Lean_Json_mkObj(v___x_1460_);
lean_dec(v___x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t v_sz_1464_, size_t v_i_1465_, lean_object* v_bs_1466_){
_start:
{
uint8_t v___x_1467_; 
v___x_1467_ = lean_usize_dec_lt(v_i_1465_, v_sz_1464_);
if (v___x_1467_ == 0)
{
uint8_t v_tag_1468_; 
v_tag_1468_ = 1;
struct lean_results_1 _res = {v_bs_1466_, v_tag_1468_};
return _res;
}
else
{
lean_object* v_v_1469_; lean_object* v___y_1470_; uint8_t v___y_1471_; 
v_v_1469_ = lean_array_uget_borrowed(v_bs_1466_, v_i_1465_);
lean_inc(v_v_1469_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_v_1469_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
if (v___y_1471_ == 0)
{
uint8_t v_tag_1472_; 
lean_dec_ref(v_bs_1466_);
v_tag_1472_ = 0;
struct lean_results_1 _res = {v___y_1470_, v_tag_1472_};
return _res;
}
else
{
lean_object* v___x_1473_; lean_object* v_bs_x27_1474_; size_t v___x_1475_; size_t v___x_1476_; lean_object* v___x_1477_; 
v___x_1473_ = lean_unsigned_to_nat(0u);
v_bs_x27_1474_ = lean_array_uset(v_bs_1466_, v_i_1465_, v___x_1473_);
v___x_1475_ = ((size_t)1ULL);
v___x_1476_ = lean_usize_add(v_i_1465_, v___x_1475_);
v___x_1477_ = lean_array_uset(v_bs_x27_1474_, v_i_1465_, v___y_1470_);
v_i_1465_ = v___x_1476_;
v_bs_1466_ = v___x_1477_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object* v_sz_1480_, lean_object* v_i_1481_, lean_object* v_bs_1482_){
_start:
{
size_t v_sz_boxed_1483_; size_t v_i_boxed_1484_; lean_object* v_res_1485_; 
v_sz_boxed_1483_ = lean_unbox_usize(v_sz_1480_);
lean_dec(v_sz_1480_);
v_i_boxed_1484_ = lean_unbox_usize(v_i_1481_);
lean_dec(v_i_1481_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_boxed_1483_, v_i_boxed_1484_, v_bs_1482_);
v_res_1485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1485_, 0, _res.v0);
}
return v_res_1485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object* v_x_1488_){
_start:
{
if (lean_obj_tag(v_x_1488_) == 4)
{
lean_object* v_elems_1489_; size_t v_sz_1490_; size_t v___x_1491_; 
v_elems_1489_ = lean_ctor_get(v_x_1488_, 0);
lean_inc_ref(v_elems_1489_);
lean_dec_ref_known(v_x_1488_, 1);
v_sz_1490_ = lean_array_size(v_elems_1489_);
v___x_1491_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_1490_, v___x_1491_, v_elems_1489_);
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v_tag_1500_; 
v___x_1494_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1495_ = lean_unsigned_to_nat(80u);
v___x_1496_ = l_Lean_Json_pretty(v_x_1488_, v___x_1495_);
v___x_1497_ = lean_string_append(v___x_1494_, v___x_1496_);
lean_dec_ref(v___x_1496_);
v___x_1498_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1499_ = lean_string_append(v___x_1497_, v___x_1498_);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v___x_1499_, v_tag_1500_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___boxed(lean_object* v_x_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v_x_1501_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
return v_res_1502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object* v_j_1503_, lean_object* v_k_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l_Lean_Json_getObjValD(v_j_1503_, v_k_1504_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v___x_1505_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object* v_j_1508_, lean_object* v_k_1509_){
_start:
{
lean_object* v_res_1510_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_j_1508_, v_k_1509_);
v_res_1510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1510_, 0, _res.v0);
}
lean_dec_ref(v_k_1509_);
lean_dec(v_j_1508_);
return v_res_1510_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1511_, size_t v_i_1512_, lean_object* v_bs_1513_){
_start:
{
uint8_t v___x_1514_; 
v___x_1514_ = lean_usize_dec_lt(v_i_1512_, v_sz_1511_);
if (v___x_1514_ == 0)
{
uint8_t v_tag_1515_; 
v_tag_1515_ = 1;
struct lean_results_1 _res = {v_bs_1513_, v_tag_1515_};
return _res;
}
else
{
lean_object* v_v_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v_v_1516_ = lean_array_uget_borrowed(v_bs_1513_, v_i_1512_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_1516_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
uint8_t v_tag_1519_; 
lean_dec_ref(v_bs_1513_);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___y_1517_, v_tag_1519_};
return _res;
}
else
{
lean_object* v___x_1520_; lean_object* v_bs_x27_1521_; size_t v___x_1522_; size_t v___x_1523_; lean_object* v___x_1524_; 
v___x_1520_ = lean_unsigned_to_nat(0u);
v_bs_x27_1521_ = lean_array_uset(v_bs_1513_, v_i_1512_, v___x_1520_);
v___x_1522_ = ((size_t)1ULL);
v___x_1523_ = lean_usize_add(v_i_1512_, v___x_1522_);
v___x_1524_ = lean_array_uset(v_bs_x27_1521_, v_i_1512_, v___y_1517_);
v_i_1512_ = v___x_1523_;
v_bs_1513_ = v___x_1524_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1527_, lean_object* v_i_1528_, lean_object* v_bs_1529_){
_start:
{
size_t v_sz_boxed_1530_; size_t v_i_boxed_1531_; lean_object* v_res_1532_; 
v_sz_boxed_1530_ = lean_unbox_usize(v_sz_1527_);
lean_dec(v_sz_1527_);
v_i_boxed_1531_ = lean_unbox_usize(v_i_1528_);
lean_dec(v_i_1528_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1530_, v_i_boxed_1531_, v_bs_1529_);
v_res_1532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1532_, 0, _res.v0);
}
return v_res_1532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object* v_x_1533_){
_start:
{
if (lean_obj_tag(v_x_1533_) == 4)
{
lean_object* v_elems_1534_; size_t v_sz_1535_; size_t v___x_1536_; 
v_elems_1534_ = lean_ctor_get(v_x_1533_, 0);
lean_inc_ref(v_elems_1534_);
lean_dec_ref_known(v_x_1533_, 1);
v_sz_1535_ = lean_array_size(v_elems_1534_);
v___x_1536_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_1535_, v___x_1536_, v_elems_1534_);
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v_tag_1545_; 
v___x_1539_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1540_ = lean_unsigned_to_nat(80u);
v___x_1541_ = l_Lean_Json_pretty(v_x_1533_, v___x_1540_);
v___x_1542_ = lean_string_append(v___x_1539_, v___x_1541_);
lean_dec_ref(v___x_1541_);
v___x_1543_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1544_ = lean_string_append(v___x_1542_, v___x_1543_);
v_tag_1545_ = 0;
struct lean_results_1 _res = {v___x_1544_, v_tag_1545_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2___boxed(lean_object* v_x_1546_){
_start:
{
lean_object* v_res_1547_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(v_x_1546_);
v_res_1547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1547_, 0, _res.v0);
}
return v_res_1547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object* v_j_1548_, lean_object* v_k_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_Json_getObjValD(v_j_1548_, v_k_1549_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(v___x_1550_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object* v_j_1553_, lean_object* v_k_1554_){
_start:
{
lean_object* v_res_1555_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_j_1553_, v_k_1554_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec_ref(v_k_1554_);
lean_dec(v_j_1553_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1556_, size_t v_i_1557_, lean_object* v_bs_1558_){
_start:
{
uint8_t v___x_1559_; 
v___x_1559_ = lean_usize_dec_lt(v_i_1557_, v_sz_1556_);
if (v___x_1559_ == 0)
{
uint8_t v_tag_1560_; 
v_tag_1560_ = 1;
struct lean_results_1 _res = {v_bs_1558_, v_tag_1560_};
return _res;
}
else
{
lean_object* v_v_1561_; lean_object* v___y_1562_; uint8_t v___y_1563_; 
v_v_1561_ = lean_array_uget_borrowed(v_bs_1558_, v_i_1557_);
{
struct lean_results_1 _res = l_Lean_instFromJsonImport_fromJson(v_v_1561_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
if (v___y_1563_ == 0)
{
uint8_t v_tag_1564_; 
lean_dec_ref(v_bs_1558_);
v_tag_1564_ = 0;
struct lean_results_1 _res = {v___y_1562_, v_tag_1564_};
return _res;
}
else
{
lean_object* v___x_1565_; lean_object* v_bs_x27_1566_; size_t v___x_1567_; size_t v___x_1568_; lean_object* v___x_1569_; 
v___x_1565_ = lean_unsigned_to_nat(0u);
v_bs_x27_1566_ = lean_array_uset(v_bs_1558_, v_i_1557_, v___x_1565_);
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_add(v_i_1557_, v___x_1567_);
v___x_1569_ = lean_array_uset(v_bs_x27_1566_, v_i_1557_, v___y_1562_);
v_i_1557_ = v___x_1568_;
v_bs_1558_ = v___x_1569_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1572_, lean_object* v_i_1573_, lean_object* v_bs_1574_){
_start:
{
size_t v_sz_boxed_1575_; size_t v_i_boxed_1576_; lean_object* v_res_1577_; 
v_sz_boxed_1575_ = lean_unbox_usize(v_sz_1572_);
lean_dec(v_sz_1572_);
v_i_boxed_1576_ = lean_unbox_usize(v_i_1573_);
lean_dec(v_i_1573_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1575_, v_i_boxed_1576_, v_bs_1574_);
v_res_1577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1577_, 0, _res.v0);
}
return v_res_1577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object* v_x_1578_){
_start:
{
if (lean_obj_tag(v_x_1578_) == 4)
{
lean_object* v_elems_1579_; size_t v_sz_1580_; size_t v___x_1581_; 
v_elems_1579_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_elems_1579_);
lean_dec_ref_known(v_x_1578_, 1);
v_sz_1580_ = lean_array_size(v_elems_1579_);
v___x_1581_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_1580_, v___x_1581_, v_elems_1579_);
}
else
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v_tag_1590_; 
v___x_1584_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1585_ = lean_unsigned_to_nat(80u);
v___x_1586_ = l_Lean_Json_pretty(v_x_1578_, v___x_1585_);
v___x_1587_ = lean_string_append(v___x_1584_, v___x_1586_);
lean_dec_ref(v___x_1586_);
v___x_1588_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1589_ = lean_string_append(v___x_1587_, v___x_1588_);
v_tag_1590_ = 0;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0___boxed(lean_object* v_x_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(v_x_1591_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
return v_res_1592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object* v_j_1593_, lean_object* v_k_1594_){
_start:
{
lean_object* v___x_1595_; 
v___x_1595_ = l_Lean_Json_getObjValD(v_j_1593_, v_k_1594_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(v___x_1595_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0___boxed(lean_object* v_j_1598_, lean_object* v_k_1599_){
_start:
{
lean_object* v_res_1600_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_j_1598_, v_k_1599_);
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
lean_dec_ref(v_k_1599_);
lean_dec(v_j_1598_);
return v_res_1600_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4(void){
_start:
{
uint8_t v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1608_ = 1;
v___x_1609_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3));
v___x_1610_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1609_, v___x_1608_);
return v___x_1610_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5));
v___x_1613_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4);
v___x_1614_ = lean_string_append(v___x_1613_, v___x_1612_);
return v___x_1614_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1617_ = 1;
v___x_1618_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7));
v___x_1619_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1618_, v___x_1617_);
return v___x_1619_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1620_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8);
v___x_1621_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1622_ = lean_string_append(v___x_1621_, v___x_1620_);
return v___x_1622_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1625_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9);
v___x_1626_ = lean_string_append(v___x_1625_, v___x_1624_);
return v___x_1626_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = 1;
v___x_1630_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12));
v___x_1631_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1630_, v___x_1629_);
return v___x_1631_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1632_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13);
v___x_1633_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1634_ = lean_string_append(v___x_1633_, v___x_1632_);
return v___x_1634_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1635_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1636_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14);
v___x_1637_ = lean_string_append(v___x_1636_, v___x_1635_);
return v___x_1637_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17(void){
_start:
{
uint8_t v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1640_ = 1;
v___x_1641_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16));
v___x_1642_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1641_, v___x_1640_);
return v___x_1642_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1643_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17);
v___x_1644_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1645_ = lean_string_append(v___x_1644_, v___x_1643_);
return v___x_1645_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1647_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18);
v___x_1648_ = lean_string_append(v___x_1647_, v___x_1646_);
return v___x_1648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object* v_json_1649_){
_start:
{
lean_object* v___x_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; 
v___x_1650_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_json_1649_, v___x_1650_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
if (v___y_1652_ == 0)
{
lean_object* v___x_1653_; lean_object* v___x_1654_; uint8_t v_tag_1655_; 
v___x_1653_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11);
v___x_1654_ = lean_string_append(v___x_1653_, v___y_1651_);
lean_dec(v___y_1651_);
v_tag_1655_ = 0;
struct lean_results_1 _res = {v___x_1654_, v_tag_1655_};
return _res;
}
else
{
lean_object* v___x_1656_; lean_object* v___y_1657_; uint8_t v___y_1658_; 
v___x_1656_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_json_1649_, v___x_1656_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
if (v___y_1658_ == 0)
{
lean_object* v___x_1659_; lean_object* v___x_1660_; uint8_t v_tag_1661_; 
lean_dec(v___y_1651_);
v___x_1659_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15);
v___x_1660_ = lean_string_append(v___x_1659_, v___y_1657_);
lean_dec(v___y_1657_);
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
else
{
lean_object* v___x_1662_; lean_object* v___y_1663_; uint8_t v___y_1664_; 
v___x_1662_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_json_1649_, v___x_1662_);
v___y_1663_ = _res.v0;
v___y_1664_ = _res.v1;
}
if (v___y_1664_ == 0)
{
lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v_tag_1667_; 
lean_dec(v___y_1657_);
lean_dec(v___y_1651_);
v___x_1665_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19);
v___x_1666_ = lean_string_append(v___x_1665_, v___y_1663_);
lean_dec(v___y_1663_);
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
else
{
lean_object* v___x_1668_; uint8_t v_tag_1669_; 
v___x_1668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1668_, 0, v___y_1651_);
lean_ctor_set(v___x_1668_, 1, v___y_1657_);
lean_ctor_set(v___x_1668_, 2, v___y_1663_);
v_tag_1669_ = 1;
struct lean_results_1 _res = {v___x_1668_, v_tag_1669_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson___boxed(lean_object* v_json_1670_){
_start:
{
lean_object* v_res_1671_; 
{
struct lean_results_1 _res = l_Lean_CollectAxioms_instFromJsonRequest_fromJson(v_json_1670_);
v_res_1671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1671_, 0, _res.v0);
}
lean_dec(v_json_1670_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(size_t v_sz_1674_, size_t v_i_1675_, lean_object* v_bs_1676_){
_start:
{
uint8_t v___x_1677_; 
v___x_1677_ = lean_usize_dec_lt(v_i_1675_, v_sz_1674_);
if (v___x_1677_ == 0)
{
return v_bs_1676_;
}
else
{
lean_object* v_v_1678_; lean_object* v_axioms_1679_; lean_object* v___x_1680_; lean_object* v_bs_x27_1681_; size_t v___x_1682_; size_t v___x_1683_; lean_object* v___x_1684_; 
v_v_1678_ = lean_array_uget_borrowed(v_bs_1676_, v_i_1675_);
v_axioms_1679_ = lean_ctor_get(v_v_1678_, 0);
lean_inc_ref(v_axioms_1679_);
v___x_1680_ = lean_unsigned_to_nat(0u);
v_bs_x27_1681_ = lean_array_uset(v_bs_1676_, v_i_1675_, v___x_1680_);
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_i_1675_, v___x_1682_);
v___x_1684_ = lean_array_uset(v_bs_x27_1681_, v_i_1675_, v_axioms_1679_);
v_i_1675_ = v___x_1683_;
v_bs_1676_ = v___x_1684_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1___boxed(lean_object* v_sz_1686_, lean_object* v_i_1687_, lean_object* v_bs_1688_){
_start:
{
size_t v_sz_boxed_1689_; size_t v_i_boxed_1690_; lean_object* v_res_1691_; 
v_sz_boxed_1689_ = lean_unbox_usize(v_sz_1686_);
lean_dec(v_sz_1686_);
v_i_boxed_1690_ = lean_unbox_usize(v_i_1687_);
lean_dec(v_i_1687_);
v_res_1691_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_boxed_1689_, v_i_boxed_1690_, v_bs_1688_);
return v_res_1691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(size_t v_sz_1692_, size_t v_i_1693_, lean_object* v_bs_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
uint8_t v___x_1697_; 
v___x_1697_ = lean_usize_dec_lt(v_i_1693_, v_sz_1692_);
if (v___x_1697_ == 0)
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v_bs_1694_);
lean_ctor_set(v___x_1698_, 1, v___y_1696_);
return v___x_1698_;
}
else
{
lean_object* v_v_1699_; lean_object* v___x_1700_; lean_object* v_fst_1701_; lean_object* v_snd_1702_; lean_object* v___x_1703_; lean_object* v_bs_x27_1704_; size_t v___x_1705_; size_t v___x_1706_; lean_object* v___x_1707_; 
v_v_1699_ = lean_array_uget_borrowed(v_bs_1694_, v_i_1693_);
lean_inc(v_v_1699_);
v___x_1700_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_v_1699_, v___y_1695_, v___y_1696_);
v_fst_1701_ = lean_ctor_get(v___x_1700_, 0);
lean_inc(v_fst_1701_);
v_snd_1702_ = lean_ctor_get(v___x_1700_, 1);
lean_inc(v_snd_1702_);
lean_dec_ref(v___x_1700_);
v___x_1703_ = lean_unsigned_to_nat(0u);
v_bs_x27_1704_ = lean_array_uset(v_bs_1694_, v_i_1693_, v___x_1703_);
v___x_1705_ = ((size_t)1ULL);
v___x_1706_ = lean_usize_add(v_i_1693_, v___x_1705_);
v___x_1707_ = lean_array_uset(v_bs_x27_1704_, v_i_1693_, v_fst_1701_);
v_i_1693_ = v___x_1706_;
v_bs_1694_ = v___x_1707_;
v___y_1696_ = v_snd_1702_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed(lean_object* v_sz_1709_, lean_object* v_i_1710_, lean_object* v_bs_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
size_t v_sz_boxed_1714_; size_t v_i_boxed_1715_; lean_object* v_res_1716_; 
v_sz_boxed_1714_ = lean_unbox_usize(v_sz_1709_);
lean_dec(v_sz_1709_);
v_i_boxed_1715_ = lean_unbox_usize(v_i_1710_);
lean_dec(v_i_1710_);
v_res_1716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(v_sz_boxed_1714_, v_i_boxed_1715_, v_bs_1711_, v___y_1712_, v___y_1713_);
lean_dec_ref(v___y_1712_);
return v_res_1716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_CollectAxioms_handleRequest(lean_object* v_req_1721_, lean_object* v_importArts_1722_){
_start:
{
lean_object* v_imports_1724_; lean_object* v_searchPath_1725_; lean_object* v_consts_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; uint32_t v___x_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; uint8_t v___x_1734_; lean_object* v___y_1735_; uint8_t v___y_1736_; 
v_imports_1724_ = lean_ctor_get(v_req_1721_, 0);
lean_inc_ref(v_imports_1724_);
v_searchPath_1725_ = lean_ctor_get(v_req_1721_, 1);
lean_inc_ref(v_searchPath_1725_);
v_consts_1726_ = lean_ctor_get(v_req_1721_, 2);
lean_inc_ref(v_consts_1726_);
lean_dec_ref(v_req_1721_);
v___x_1727_ = l_Lean_searchPathRef;
v___x_1728_ = lean_array_to_list(v_searchPath_1725_);
v___x_1729_ = lean_st_ref_swap(v___x_1727_, v___x_1728_);
lean_dec(v___x_1729_);
v___x_1730_ = l_Lean_Options_empty;
v___x_1731_ = 0;
v___x_1732_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___closed__0));
v___x_1733_ = 0;
v___x_1734_ = 2;
{
struct lean_results_1 _res = l_Lean_importModules(v_imports_1724_, v___x_1730_, v___x_1731_, v___x_1732_, v___x_1733_, v___x_1733_, v___x_1734_, v_importArts_1722_, v___x_1733_);
v___y_1735_ = _res.v0;
v___y_1736_ = _res.v1;
}
if (v___y_1736_ == 0)
{
size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; size_t v_sz_1743_; lean_object* v___x_1744_; uint8_t v_tag_1745_; 
v_sz_1737_ = lean_array_size(v_consts_1726_);
v___x_1738_ = ((size_t)0ULL);
v___x_1739_ = lean_box_usize(v_sz_1737_);
v___x_1740_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___boxed__const__1));
v___x_1741_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed), 5, 3);
lean_closure_set(v___x_1741_, 0, v___x_1739_);
lean_closure_set(v___x_1741_, 1, v___x_1740_);
lean_closure_set(v___x_1741_, 2, v_consts_1726_);
v___x_1742_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v___y_1735_, v___x_1741_, v___x_1733_);
v_sz_1743_ = lean_array_size(v___x_1742_);
v___x_1744_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_1743_, v___x_1738_, v___x_1742_);
v_tag_1745_ = 0;
struct lean_results_1 _res = {v___x_1744_, v_tag_1745_};
return _res;
}
else
{
uint8_t v_tag_1746_; 
lean_dec_ref(v_consts_1726_);
v_tag_1746_ = 1;
struct lean_results_1 _res = {v___y_1735_, v_tag_1746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object* v_req_1747_, lean_object* v_importArts_1748_, lean_object* v_a_1749_){
_start:
{
lean_object* v_res_1750_; 
{
struct lean_results_1 _res = l_Lean_CollectAxioms_handleRequest(v_req_1747_, v_importArts_1748_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
return v_res_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v_tag_1759_; 
v___x_1757_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_));
v___x_1758_ = lean_st_mk_ref(v___x_1757_);
v_tag_1759_ = 0;
struct lean_results_1 _res = {v___x_1758_, v_tag_1759_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object* v_a_1760_){
_start:
{
lean_object* v_res_1761_; 
{
struct lean_results_1 _res = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
return v_res_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object* v_e_1762_){
_start:
{
if (lean_ptr_tag(v_e_1762_) == 0)
{
lean_object* v_a_1764_; lean_object* v___x_1765_; uint8_t v_tag_1766_; 
v_a_1764_ = lean_ctor_get(v_e_1762_, 0);
lean_inc(v_a_1764_);
lean_dec_ref_known(v_e_1762_, 1);
v___x_1765_ = lean_mk_io_user_error(v_a_1764_);
v_tag_1766_ = 1;
struct lean_results_1 _res = {v___x_1765_, v_tag_1766_};
return _res;
}
else
{
lean_object* v_a_1767_; uint8_t v_tag_1768_; 
v_a_1767_ = lean_ctor_get(v_e_1762_, 0);
lean_inc(v_a_1767_);
lean_dec_ref_known(v_e_1762_, 1);
v_tag_1768_ = 0;
struct lean_results_1 _res = {v_a_1767_, v_tag_1768_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object* v_e_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object* v_00_u03b1_1772_, lean_object* v_e_1773_){
_start:
{
return l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1773_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object* v_00_u03b1_1777_, lean_object* v_e_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_res_1780_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(v_00_u03b1_1777_, v_e_1778_);
v_res_1780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1780_, 0, _res.v0);
}
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object* v_t_1781_, lean_object* v_k_1782_, lean_object* v_fallback_1783_){
_start:
{
if (!lean_is_scalar(v_t_1781_))
{
lean_object* v_k_1784_; lean_object* v_v_1785_; lean_object* v_l_1786_; lean_object* v_r_1787_; uint8_t v___x_1788_; 
v_k_1784_ = lean_ctor_get(v_t_1781_, 1);
v_v_1785_ = lean_ctor_get(v_t_1781_, 2);
v_l_1786_ = lean_ctor_get(v_t_1781_, 3);
v_r_1787_ = lean_ctor_get(v_t_1781_, 4);
v___x_1788_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1782_, v_k_1784_);
switch(v___x_1788_)
{
case 0:
{
v_t_1781_ = v_l_1786_;
goto _start;
}
case 1:
{
lean_inc(v_v_1785_);
return v_v_1785_;
}
case 2:
{
v_t_1781_ = v_r_1787_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_1783_);
return v_fallback_1783_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object* v_t_1791_, lean_object* v_k_1792_, lean_object* v_fallback_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_1791_, v_k_1792_, v_fallback_1793_);
lean_dec(v_fallback_1793_);
lean_dec(v_k_1792_);
lean_dec(v_t_1791_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object* v_cached_1795_, lean_object* v_as_1796_, size_t v_i_1797_, size_t v_stop_1798_, lean_object* v_b_1799_){
_start:
{
uint8_t v___x_1800_; 
v___x_1800_ = lean_usize_dec_eq(v_i_1797_, v_stop_1798_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; size_t v___x_1805_; size_t v___x_1806_; 
v___x_1801_ = lean_array_uget_borrowed(v_as_1796_, v_i_1797_);
v___x_1802_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_1803_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_cached_1795_, v___x_1801_, v___x_1802_);
v___x_1804_ = l_Array_append___redArg(v_b_1799_, v___x_1803_);
lean_dec(v___x_1803_);
v___x_1805_ = ((size_t)1ULL);
v___x_1806_ = lean_usize_add(v_i_1797_, v___x_1805_);
v_i_1797_ = v___x_1806_;
v_b_1799_ = v___x_1804_;
goto _start;
}
else
{
return v_b_1799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object* v_cached_1808_, lean_object* v_as_1809_, lean_object* v_i_1810_, lean_object* v_stop_1811_, lean_object* v_b_1812_){
_start:
{
size_t v_i_boxed_1813_; size_t v_stop_boxed_1814_; lean_object* v_res_1815_; 
v_i_boxed_1813_ = lean_unbox_usize(v_i_1810_);
lean_dec(v_i_1810_);
v_stop_boxed_1814_ = lean_unbox_usize(v_stop_1811_);
lean_dec(v_stop_1811_);
v_res_1815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1808_, v_as_1809_, v_i_boxed_1813_, v_stop_boxed_1814_, v_b_1812_);
lean_dec_ref(v_as_1809_);
lean_dec(v_cached_1808_);
return v_res_1815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object* v_as_1816_, size_t v_sz_1817_, size_t v_i_1818_, lean_object* v_b_1819_){
_start:
{
uint8_t v___x_1821_; 
v___x_1821_ = lean_usize_dec_lt(v_i_1818_, v_sz_1817_);
if (v___x_1821_ == 0)
{
uint8_t v_tag_1822_; 
v_tag_1822_ = 0;
struct lean_results_1 _res = {v_b_1819_, v_tag_1822_};
return _res;
}
else
{
lean_object* v_snd_1823_; lean_object* v_fst_1824_; lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1858_; 
v_snd_1823_ = lean_ctor_get(v_b_1819_, 1);
v_fst_1824_ = lean_ctor_get(v_b_1819_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v_b_1819_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1826_ = v_b_1819_;
v_isShared_1827_ = v_isSharedCheck_1858_;
goto v_resetjp_1825_;
}
else
{
lean_inc(v_snd_1823_);
lean_inc(v_fst_1824_);
lean_dec(v_b_1819_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1858_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v_array_1828_; lean_object* v_start_1829_; lean_object* v_stop_1830_; uint8_t v___x_1831_; 
v_array_1828_ = lean_ctor_get(v_snd_1823_, 0);
v_start_1829_ = lean_ctor_get(v_snd_1823_, 1);
v_stop_1830_ = lean_ctor_get(v_snd_1823_, 2);
v___x_1831_ = lean_nat_dec_lt(v_start_1829_, v_stop_1830_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1833_; 
if (v_isShared_1827_ == 0)
{
v___x_1833_ = v___x_1826_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_fst_1824_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v_snd_1823_);
v___x_1833_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
uint8_t v_tag_1834_; 
v_tag_1834_ = 0;
struct lean_results_1 _res = {v___x_1833_, v_tag_1834_};
return _res;
}
}
else
{
lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1854_; 
lean_inc(v_stop_1830_);
lean_inc(v_start_1829_);
lean_inc_ref(v_array_1828_);
v_isSharedCheck_1854_ = !lean_is_exclusive(v_snd_1823_);
if (v_isSharedCheck_1854_ == 0)
{
lean_object* v_unused_1855_; lean_object* v_unused_1856_; lean_object* v_unused_1857_; 
v_unused_1855_ = lean_ctor_get(v_snd_1823_, 2);
lean_dec(v_unused_1855_);
v_unused_1856_ = lean_ctor_get(v_snd_1823_, 1);
lean_dec(v_unused_1856_);
v_unused_1857_ = lean_ctor_get(v_snd_1823_, 0);
lean_dec(v_unused_1857_);
v___x_1837_ = v_snd_1823_;
v_isShared_1838_ = v_isSharedCheck_1854_;
goto v_resetjp_1836_;
}
else
{
lean_dec(v_snd_1823_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1854_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v_a_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1844_; 
v_a_1839_ = lean_array_uget_borrowed(v_as_1816_, v_i_1818_);
v___x_1840_ = lean_array_fget(v_array_1828_, v_start_1829_);
v___x_1841_ = lean_unsigned_to_nat(1u);
v___x_1842_ = lean_nat_add(v_start_1829_, v___x_1841_);
lean_dec(v_start_1829_);
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 1, v___x_1842_);
v___x_1844_ = v___x_1837_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_array_1828_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v___x_1842_);
lean_ctor_set(v_reuseFailAlloc_1853_, 2, v_stop_1830_);
v___x_1844_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
lean_object* v___x_1845_; lean_object* v___x_1847_; 
lean_inc(v_a_1839_);
v___x_1845_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_a_1839_, v___x_1840_, v_fst_1824_);
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 1, v___x_1844_);
lean_ctor_set(v___x_1826_, 0, v___x_1845_);
v___x_1847_ = v___x_1826_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1845_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v___x_1844_);
v___x_1847_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
size_t v___x_1848_; size_t v___x_1849_; 
v___x_1848_ = ((size_t)1ULL);
v___x_1849_ = lean_usize_add(v_i_1818_, v___x_1848_);
v_i_1818_ = v___x_1849_;
v_b_1819_ = v___x_1847_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object* v_as_1859_, lean_object* v_sz_1860_, lean_object* v_i_1861_, lean_object* v_b_1862_, lean_object* v___y_1863_){
_start:
{
size_t v_sz_boxed_1864_; size_t v_i_boxed_1865_; lean_object* v_res_1866_; 
v_sz_boxed_1864_ = lean_unbox_usize(v_sz_1860_);
lean_dec(v_sz_1860_);
v_i_boxed_1865_ = lean_unbox_usize(v_i_1861_);
lean_dec(v_i_1861_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v_as_1859_, v_sz_boxed_1864_, v_i_boxed_1865_, v_b_1862_);
v_res_1866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1866_, 0, _res.v0);
}
lean_dec_ref(v_as_1859_);
return v_res_1866_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object* v_xs_1867_, lean_object* v_ys_1868_, lean_object* v_x_1869_){
_start:
{
lean_object* v_zero_1870_; uint8_t v_isZero_1871_; 
v_zero_1870_ = lean_unsigned_to_nat(0u);
v_isZero_1871_ = lean_nat_dec_eq(v_x_1869_, v_zero_1870_);
if (v_isZero_1871_ == 1)
{
lean_dec(v_x_1869_);
return v_isZero_1871_;
}
else
{
lean_object* v_one_1872_; lean_object* v_n_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; uint8_t v___x_1876_; 
v_one_1872_ = lean_unsigned_to_nat(1u);
v_n_1873_ = lean_nat_sub(v_x_1869_, v_one_1872_);
lean_dec(v_x_1869_);
v___x_1874_ = lean_array_fget_borrowed(v_xs_1867_, v_n_1873_);
v___x_1875_ = lean_array_fget_borrowed(v_ys_1868_, v_n_1873_);
v___x_1876_ = l_Lean_instBEqImport_beq(v___x_1874_, v___x_1875_);
if (v___x_1876_ == 0)
{
lean_dec(v_n_1873_);
return v___x_1876_;
}
else
{
v_x_1869_ = v_n_1873_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object* v_xs_1878_, lean_object* v_ys_1879_, lean_object* v_x_1880_){
_start:
{
uint8_t v_res_1881_; lean_object* v_r_1882_; 
v_res_1881_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_1878_, v_ys_1879_, v_x_1880_);
lean_dec_ref(v_ys_1879_);
lean_dec_ref(v_xs_1878_);
v_r_1882_ = lean_box(v_res_1881_);
return v_r_1882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object* v___y_1883_, lean_object* v_as_1884_, size_t v_i_1885_, size_t v_stop_1886_, lean_object* v_b_1887_){
_start:
{
lean_object* v___y_1889_; uint8_t v___x_1893_; 
v___x_1893_ = lean_usize_dec_eq(v_i_1885_, v_stop_1886_);
if (v___x_1893_ == 0)
{
lean_object* v___x_1894_; uint8_t v___x_1895_; 
v___x_1894_ = lean_array_uget_borrowed(v_as_1884_, v_i_1885_);
v___x_1895_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___x_1894_, v___y_1883_);
if (v___x_1895_ == 0)
{
lean_object* v___x_1896_; 
lean_inc(v___x_1894_);
v___x_1896_ = lean_array_push(v_b_1887_, v___x_1894_);
v___y_1889_ = v___x_1896_;
goto v___jp_1888_;
}
else
{
v___y_1889_ = v_b_1887_;
goto v___jp_1888_;
}
}
else
{
return v_b_1887_;
}
v___jp_1888_:
{
size_t v___x_1890_; size_t v___x_1891_; 
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_add(v_i_1885_, v___x_1890_);
v_i_1885_ = v___x_1891_;
v_b_1887_ = v___y_1889_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object* v___y_1897_, lean_object* v_as_1898_, lean_object* v_i_1899_, lean_object* v_stop_1900_, lean_object* v_b_1901_){
_start:
{
size_t v_i_boxed_1902_; size_t v_stop_boxed_1903_; lean_object* v_res_1904_; 
v_i_boxed_1902_ = lean_unbox_usize(v_i_1899_);
lean_dec(v_i_1899_);
v_stop_boxed_1903_ = lean_unbox_usize(v_stop_1900_);
lean_dec(v_stop_1900_);
v_res_1904_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_1897_, v_as_1898_, v_i_boxed_1902_, v_stop_boxed_1903_, v_b_1901_);
lean_dec_ref(v_as_1898_);
lean_dec(v___y_1897_);
return v_res_1904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t v_sz_1905_, size_t v_i_1906_, lean_object* v_bs_1907_){
_start:
{
uint8_t v___x_1908_; 
v___x_1908_ = lean_usize_dec_lt(v_i_1906_, v_sz_1905_);
if (v___x_1908_ == 0)
{
uint8_t v_tag_1909_; 
v_tag_1909_ = 1;
struct lean_results_1 _res = {v_bs_1907_, v_tag_1909_};
return _res;
}
else
{
lean_object* v_v_1910_; lean_object* v___y_1911_; uint8_t v___y_1912_; 
v_v_1910_ = lean_array_uget_borrowed(v_bs_1907_, v_i_1906_);
lean_inc(v_v_1910_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v_v_1910_);
v___y_1911_ = _res.v0;
v___y_1912_ = _res.v1;
}
if (v___y_1912_ == 0)
{
uint8_t v_tag_1913_; 
lean_dec_ref(v_bs_1907_);
v_tag_1913_ = 0;
struct lean_results_1 _res = {v___y_1911_, v_tag_1913_};
return _res;
}
else
{
lean_object* v___x_1914_; lean_object* v_bs_x27_1915_; size_t v___x_1916_; size_t v___x_1917_; lean_object* v___x_1918_; 
v___x_1914_ = lean_unsigned_to_nat(0u);
v_bs_x27_1915_ = lean_array_uset(v_bs_1907_, v_i_1906_, v___x_1914_);
v___x_1916_ = ((size_t)1ULL);
v___x_1917_ = lean_usize_add(v_i_1906_, v___x_1916_);
v___x_1918_ = lean_array_uset(v_bs_x27_1915_, v_i_1906_, v___y_1911_);
v_i_1906_ = v___x_1917_;
v_bs_1907_ = v___x_1918_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object* v_sz_1921_, lean_object* v_i_1922_, lean_object* v_bs_1923_){
_start:
{
size_t v_sz_boxed_1924_; size_t v_i_boxed_1925_; lean_object* v_res_1926_; 
v_sz_boxed_1924_ = lean_unbox_usize(v_sz_1921_);
lean_dec(v_sz_1921_);
v_i_boxed_1925_ = lean_unbox_usize(v_i_1922_);
lean_dec(v_i_1922_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_boxed_1924_, v_i_boxed_1925_, v_bs_1923_);
v_res_1926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1926_, 0, _res.v0);
}
return v_res_1926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object* v_x_1927_){
_start:
{
if (lean_obj_tag(v_x_1927_) == 4)
{
lean_object* v_elems_1928_; size_t v_sz_1929_; size_t v___x_1930_; 
v_elems_1928_ = lean_ctor_get(v_x_1927_, 0);
lean_inc_ref(v_elems_1928_);
lean_dec_ref_known(v_x_1927_, 1);
v_sz_1929_ = lean_array_size(v_elems_1928_);
v___x_1930_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_1929_, v___x_1930_, v_elems_1928_);
}
else
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; uint8_t v_tag_1939_; 
v___x_1933_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1934_ = lean_unsigned_to_nat(80u);
v___x_1935_ = l_Lean_Json_pretty(v_x_1927_, v___x_1934_);
v___x_1936_ = lean_string_append(v___x_1933_, v___x_1935_);
lean_dec_ref(v___x_1935_);
v___x_1937_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1938_ = lean_string_append(v___x_1936_, v___x_1937_);
v_tag_1939_ = 0;
struct lean_results_1 _res = {v___x_1938_, v_tag_1939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4___boxed(lean_object* v_x_1940_){
_start:
{
lean_object* v_res_1941_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(v_x_1940_);
v_res_1941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1941_, 0, _res.v0);
}
return v_res_1941_;
}
}
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7(void){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1952_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4));
v___x_1953_ = lean_unsigned_to_nat(4u);
v___x_1954_ = lean_mk_empty_array_with_capacity(v___x_1953_);
v___x_1955_ = lean_array_push(v___x_1954_, v___x_1952_);
return v___x_1955_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object* v_env_1964_, lean_object* v_fileName_1965_, uint8_t v_inServer_1966_, lean_object* v_consts_1967_){
_start:
{
lean_object* v_cached_1970_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___x_1986_; lean_object* v_imports_1987_; lean_object* v___x_1988_; lean_object* v___y_1990_; lean_object* v___y_1991_; lean_object* v___y_1992_; lean_object* v___y_1993_; lean_object* v___y_1994_; lean_object* v___x_2019_; uint8_t v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; uint8_t v___y_2073_; lean_object* v___y_2074_; lean_object* v_fst_2085_; lean_object* v_snd_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_1986_ = l_Lean_Environment_header(v_env_1964_);
v_imports_1987_ = lean_ctor_get(v___x_1986_, 1);
lean_inc_ref(v_imports_1987_);
lean_dec_ref(v___x_1986_);
v___x_1988_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
v___x_2019_ = lean_st_ref_get(v___x_1988_);
v_fst_2085_ = lean_ctor_get(v___x_2019_, 0);
lean_inc(v_fst_2085_);
v_snd_2086_ = lean_ctor_get(v___x_2019_, 1);
lean_inc(v_snd_2086_);
lean_dec(v___x_2019_);
v___x_2087_ = lean_array_get_size(v_fst_2085_);
v___x_2088_ = lean_array_get_size(v_imports_1987_);
v___x_2089_ = lean_nat_dec_eq(v___x_2087_, v___x_2088_);
if (v___x_2089_ == 0)
{
lean_dec(v_snd_2086_);
lean_dec(v_fst_2085_);
goto v___jp_2082_;
}
else
{
uint8_t v___x_2090_; 
v___x_2090_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_fst_2085_, v_imports_1987_, v___x_2087_);
lean_dec(v_fst_2085_);
if (v___x_2090_ == 0)
{
lean_dec(v_snd_2086_);
goto v___jp_2082_;
}
else
{
v___y_2073_ = v___x_2089_;
v___y_2074_ = v_snd_2086_;
goto v___jp_2072_;
}
}
v___jp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; uint8_t v___x_1974_; 
v___x_1971_ = lean_unsigned_to_nat(0u);
v___x_1972_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0));
v___x_1973_ = lean_array_get_size(v_consts_1967_);
v___x_1974_ = lean_nat_dec_lt(v___x_1971_, v___x_1973_);
if (v___x_1974_ == 0)
{
uint8_t v_tag_1975_; 
lean_dec(v_cached_1970_);
v_tag_1975_ = 0;
struct lean_results_1 _res = {v___x_1972_, v_tag_1975_};
return _res;
}
else
{
size_t v___x_1976_; size_t v___x_1977_; lean_object* v___x_1978_; uint8_t v_tag_1979_; 
v___x_1976_ = ((size_t)0ULL);
v___x_1977_ = lean_usize_of_nat(v___x_1973_);
v___x_1978_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1970_, v_consts_1967_, v___x_1976_, v___x_1977_, v___x_1972_);
lean_dec(v_cached_1970_);
v_tag_1979_ = 0;
struct lean_results_1 _res = {v___x_1978_, v_tag_1979_};
return _res;
}
}
v___jp_1980_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; uint8_t v_tag_1985_; 
lean_inc_ref(v___y_1981_);
v___x_1983_ = lean_string_append(v___y_1981_, v___y_1982_);
v___x_1984_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
v_tag_1985_ = 1;
struct lean_results_1 _res = {v___x_1984_, v_tag_1985_};
return _res;
}
v___jp_1989_:
{
lean_object* v___y_1995_; uint8_t v___y_1996_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v___y_1994_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
if (v___y_1996_ == 0)
{
lean_object* v___x_1997_; uint8_t v___x_1998_; 
v___x_1997_ = lean_array_get_size(v___y_1995_);
v___x_1998_ = lean_nat_dec_eq(v___x_1997_, v___y_1991_);
lean_dec(v___y_1991_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; uint8_t v_tag_2000_; 
lean_dec(v___y_1995_);
lean_dec(v___y_1993_);
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1990_);
lean_dec_ref(v_imports_1987_);
v___x_1999_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2));
v_tag_2000_ = 1;
struct lean_results_1 _res = {v___x_1999_, v_tag_2000_};
return _res;
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2002_; size_t v_sz_2003_; size_t v___x_2004_; lean_object* v___y_2005_; uint8_t v___y_2006_; 
v___x_2001_ = l_Array_toSubarray___redArg(v___y_1995_, v___y_1993_, v___x_1997_);
v___x_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___y_1992_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v_sz_2003_ = lean_array_size(v___y_1990_);
v___x_2004_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v___y_1990_, v_sz_2003_, v___x_2004_, v___x_2002_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
lean_dec_ref(v___y_1990_);
if (v___y_2006_ == 0)
{
lean_object* v_fst_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2015_; 
v_fst_2007_ = lean_ctor_get(v___y_2005_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___y_2005_);
if (v_isSharedCheck_2015_ == 0)
{
lean_object* v_unused_2016_; 
v_unused_2016_ = lean_ctor_get(v___y_2005_, 1);
lean_dec(v_unused_2016_);
v___x_2009_ = v___y_2005_;
v_isShared_2010_ = v_isSharedCheck_2015_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_fst_2007_);
lean_dec(v___y_2005_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2015_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
lean_inc(v_fst_2007_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 1, v_fst_2007_);
lean_ctor_set(v___x_2009_, 0, v_imports_1987_);
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_imports_1987_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_fst_2007_);
v___x_2012_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; 
v___x_2013_ = lean_st_ref_swap(v___x_1988_, v___x_2012_);
lean_dec(v___x_2013_);
v_cached_1970_ = v_fst_2007_;
goto v___jp_1969_;
}
}
}
else
{
uint8_t v_tag_2017_; 
lean_dec_ref(v_imports_1987_);
v_tag_2017_ = 1;
struct lean_results_1 _res = {v___y_2005_, v_tag_2017_};
return _res;
}
}
}
else
{
uint8_t v_tag_2018_; 
lean_dec(v___y_1993_);
lean_dec(v___y_1992_);
lean_dec(v___y_1991_);
lean_dec_ref(v___y_1990_);
lean_dec_ref(v_imports_1987_);
v_tag_2018_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_2018_};
return _res;
}
}
v___jp_2020_:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; 
v___x_2024_ = lean_array_get_size(v___y_2023_);
v___x_2025_ = lean_unsigned_to_nat(0u);
v___x_2026_ = lean_nat_dec_eq(v___x_2024_, v___x_2025_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___y_2031_; uint8_t v___y_2032_; 
v___x_2027_ = l_Lean_searchPathRef;
v___x_2028_ = lean_st_ref_get(v___x_2027_);
v___x_2029_ = lean_array_mk(v___x_2028_);
lean_inc_ref(v___y_2023_);
lean_inc_ref(v_imports_1987_);
v___x_2030_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2030_, 0, v_imports_1987_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
lean_ctor_set(v___x_2030_, 2, v___y_2023_);
{
struct lean_results_1 _res = l_Lean_determineLakePath();
v___y_2031_ = _res.v0;
v___y_2032_ = _res.v1;
}
if (v___y_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___y_2048_; uint8_t v___y_2049_; 
v___x_2033_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3));
v___x_2034_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5));
v___x_2035_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6));
v___x_2036_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7);
v___x_2037_ = lean_array_push(v___x_2036_, v_fileName_1965_);
v___x_2038_ = lean_array_push(v___x_2037_, v___x_2034_);
v___x_2039_ = lean_array_push(v___x_2038_, v___x_2035_);
v___x_2040_ = lean_box(0);
v___x_2041_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8));
v___x_2042_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2042_, 0, v___x_2033_);
lean_ctor_set(v___x_2042_, 1, v___y_2031_);
lean_ctor_set(v___x_2042_, 2, v___x_2039_);
lean_ctor_set(v___x_2042_, 3, v___x_2040_);
lean_ctor_set(v___x_2042_, 4, v___x_2041_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*5, v___y_2021_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*5 + 1, v___x_2026_);
v___x_2043_ = l_Lean_CollectAxioms_instToJsonRequest_toJson(v___x_2030_);
v___x_2044_ = l_Lean_Json_compress(v___x_2043_);
v___x_2045_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9));
v___x_2046_ = lean_string_append(v___x_2044_, v___x_2045_);
v___x_2047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2046_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_2042_, v___x_2047_);
v___y_2048_ = _res.v0;
v___y_2049_ = _res.v1;
}
if (v___y_2049_ == 0)
{
uint32_t v_exitCode_2050_; lean_object* v_stdout_2051_; lean_object* v_stderr_2052_; uint32_t v___x_2053_; uint8_t v___x_2054_; 
v_exitCode_2050_ = lean_ctor_get_uint32(v___y_2048_, sizeof(void*)*2);
v_stdout_2051_ = lean_ctor_get(v___y_2048_, 0);
lean_inc_ref(v_stdout_2051_);
v_stderr_2052_ = lean_ctor_get(v___y_2048_, 1);
lean_inc_ref(v_stderr_2052_);
lean_dec(v___y_2048_);
v___x_2053_ = 0;
v___x_2054_ = lean_uint32_dec_eq(v_exitCode_2050_, v___x_2053_);
if (v___x_2054_ == 0)
{
uint32_t v___x_2055_; uint8_t v___x_2056_; 
lean_dec_ref(v_stdout_2051_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v_imports_1987_);
v___x_2055_ = 3;
v___x_2056_ = lean_uint32_dec_eq(v_exitCode_2050_, v___x_2055_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v_tag_2062_; 
v___x_2057_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10));
v___x_2058_ = lean_string_append(v___x_2057_, v_stderr_2052_);
lean_dec_ref(v_stderr_2052_);
v___x_2059_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11));
v___x_2060_ = lean_string_append(v___x_2058_, v___x_2059_);
v___x_2061_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___x_2061_, v_tag_2062_};
return _res;
}
else
{
lean_object* v___x_2063_; 
lean_dec_ref(v_stderr_2052_);
v___x_2063_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12));
if (v_inServer_1966_ == 0)
{
lean_object* v___x_2064_; 
v___x_2064_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_1981_ = v___x_2063_;
v___y_1982_ = v___x_2064_;
goto v___jp_1980_;
}
else
{
lean_object* v___x_2065_; 
v___x_2065_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14));
v___y_1981_ = v___x_2063_;
v___y_1982_ = v___x_2065_;
goto v___jp_1980_;
}
}
}
else
{
lean_object* v___y_2066_; uint8_t v___y_2067_; 
lean_dec_ref(v_stderr_2052_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_stdout_2051_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
if (v___y_2067_ == 0)
{
lean_object* v___x_2068_; 
v___x_2068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2068_, 0, v___y_2066_);
v___y_1990_ = v___y_2023_;
v___y_1991_ = v___x_2024_;
v___y_1992_ = v___y_2022_;
v___y_1993_ = v___x_2025_;
v___y_1994_ = v___x_2068_;
goto v___jp_1989_;
}
else
{
lean_object* v___x_2069_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(v___y_2066_);
v___x_2069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2069_, 0, _res.v0);
}
v___y_1990_ = v___y_2023_;
v___y_1991_ = v___x_2024_;
v___y_1992_ = v___y_2022_;
v___y_1993_ = v___x_2025_;
v___y_1994_ = v___x_2069_;
goto v___jp_1989_;
}
}
}
else
{
uint8_t v_tag_2070_; 
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v_imports_1987_);
v_tag_2070_ = 1;
struct lean_results_1 _res = {v___y_2048_, v_tag_2070_};
return _res;
}
}
else
{
uint8_t v_tag_2071_; 
lean_dec_ref_known(v___x_2030_, 3);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v_imports_1987_);
lean_dec_ref(v_fileName_1965_);
v_tag_2071_ = 1;
struct lean_results_1 _res = {v___y_2031_, v_tag_2071_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2023_);
lean_dec_ref(v_imports_1987_);
lean_dec_ref(v_fileName_1965_);
v_cached_1970_ = v___y_2022_;
goto v___jp_1969_;
}
}
v___jp_2072_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v___x_2075_ = lean_unsigned_to_nat(0u);
v___x_2076_ = lean_array_get_size(v_consts_1967_);
v___x_2077_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2078_ = lean_nat_dec_lt(v___x_2075_, v___x_2076_);
if (v___x_2078_ == 0)
{
v___y_2021_ = v___y_2073_;
v___y_2022_ = v___y_2074_;
v___y_2023_ = v___x_2077_;
goto v___jp_2020_;
}
else
{
size_t v___x_2079_; size_t v___x_2080_; lean_object* v___x_2081_; 
v___x_2079_ = ((size_t)0ULL);
v___x_2080_ = lean_usize_of_nat(v___x_2076_);
v___x_2081_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_2074_, v_consts_1967_, v___x_2079_, v___x_2080_, v___x_2077_);
v___y_2021_ = v___y_2073_;
v___y_2022_ = v___y_2074_;
v___y_2023_ = v___x_2081_;
goto v___jp_2020_;
}
}
v___jp_2082_:
{
uint8_t v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = 1;
v___x_2084_ = lean_box(1);
v___y_2073_ = v___x_2083_;
v___y_2074_ = v___x_2084_;
goto v___jp_2072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed(lean_object* v_env_2091_, lean_object* v_fileName_2092_, lean_object* v_inServer_2093_, lean_object* v_consts_2094_, lean_object* v_a_2095_){
_start:
{
uint8_t v_inServer_boxed_2096_; lean_object* v_res_2097_; 
v_inServer_boxed_2096_ = lean_unbox(v_inServer_2093_);
{
struct lean_results_1 _res = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(v_env_2091_, v_fileName_2092_, v_inServer_boxed_2096_, v_consts_2094_);
v_res_2097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2097_, 0, _res.v0);
}
lean_dec_ref(v_consts_2094_);
lean_dec_ref(v_env_2091_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(lean_object* v_00_u03b4_2098_, lean_object* v_t_2099_, lean_object* v_k_2100_, lean_object* v_fallback_2101_){
_start:
{
lean_object* v___x_2102_; 
v___x_2102_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_2099_, v_k_2100_, v_fallback_2101_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___boxed(lean_object* v_00_u03b4_2103_, lean_object* v_t_2104_, lean_object* v_k_2105_, lean_object* v_fallback_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(v_00_u03b4_2103_, v_t_2104_, v_k_2105_, v_fallback_2106_);
lean_dec(v_fallback_2106_);
lean_dec(v_k_2105_);
lean_dec(v_t_2104_);
return v_res_2107_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(lean_object* v_xs_2108_, lean_object* v_ys_2109_, lean_object* v_hsz_2110_, lean_object* v_x_2111_, lean_object* v_x_2112_){
_start:
{
uint8_t v___x_2113_; 
v___x_2113_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_2108_, v_ys_2109_, v_x_2111_);
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___boxed(lean_object* v_xs_2114_, lean_object* v_ys_2115_, lean_object* v_hsz_2116_, lean_object* v_x_2117_, lean_object* v_x_2118_){
_start:
{
uint8_t v_res_2119_; lean_object* v_r_2120_; 
v_res_2119_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(v_xs_2114_, v_ys_2115_, v_hsz_2116_, v_x_2117_, v_x_2118_);
lean_dec_ref(v_ys_2115_);
lean_dec_ref(v_xs_2114_);
v_r_2120_ = lean_box(v_res_2119_);
return v_r_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(uint8_t v_x_2121_){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2122_ = lean_box(v_x_2121_);
v___x_2123_ = lean_obj_tag_nat(v___x_2122_);
lean_dec(v___x_2122_);
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl___boxed(lean_object* v_x_2124_){
_start:
{
uint8_t v_x_4__boxed_2125_; lean_object* v_res_2126_; 
v_x_4__boxed_2125_ = lean_unbox(v_x_2124_);
v_res_2126_ = l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(v_x_4__boxed_2125_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(lean_object* v_k_2127_){
_start:
{
lean_inc(v_k_2127_);
return v_k_2127_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg___boxed(lean_object* v_k_2128_){
_start:
{
lean_object* v_res_2129_; 
v_res_2129_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(v_k_2128_);
lean_dec(v_k_2128_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim(lean_object* v_motive_2130_, lean_object* v_ctorIdx_2131_, uint8_t v_t_2132_, lean_object* v_h_2133_, lean_object* v_k_2134_){
_start:
{
lean_inc(v_k_2134_);
return v_k_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___boxed(lean_object* v_motive_2135_, lean_object* v_ctorIdx_2136_, lean_object* v_t_2137_, lean_object* v_h_2138_, lean_object* v_k_2139_){
_start:
{
uint8_t v_t_boxed_2140_; lean_object* v_res_2141_; 
v_t_boxed_2140_ = lean_unbox(v_t_2137_);
v_res_2141_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim(v_motive_2135_, v_ctorIdx_2136_, v_t_boxed_2140_, v_h_2138_, v_k_2139_);
lean_dec(v_k_2139_);
lean_dec(v_ctorIdx_2136_);
return v_res_2141_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(lean_object* v_error_2142_){
_start:
{
lean_inc(v_error_2142_);
return v_error_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg___boxed(lean_object* v_error_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(v_error_2143_);
lean_dec(v_error_2143_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim(lean_object* v_motive_2145_, uint8_t v_t_2146_, lean_object* v_h_2147_, lean_object* v_error_2148_){
_start:
{
lean_inc(v_error_2148_);
return v_error_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___boxed(lean_object* v_motive_2149_, lean_object* v_t_2150_, lean_object* v_h_2151_, lean_object* v_error_2152_){
_start:
{
uint8_t v_t_boxed_2153_; lean_object* v_res_2154_; 
v_t_boxed_2153_ = lean_unbox(v_t_2150_);
v_res_2154_ = l_Lean_CollectAxioms_OnUnresolved_error_elim(v_motive_2149_, v_t_boxed_2153_, v_h_2151_, v_error_2152_);
lean_dec(v_error_2152_);
return v_res_2154_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(lean_object* v_interactive_2155_){
_start:
{
lean_inc(v_interactive_2155_);
return v_interactive_2155_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg___boxed(lean_object* v_interactive_2156_){
_start:
{
lean_object* v_res_2157_; 
v_res_2157_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(v_interactive_2156_);
lean_dec(v_interactive_2156_);
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim(lean_object* v_motive_2158_, uint8_t v_t_2159_, lean_object* v_h_2160_, lean_object* v_interactive_2161_){
_start:
{
lean_inc(v_interactive_2161_);
return v_interactive_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___boxed(lean_object* v_motive_2162_, lean_object* v_t_2163_, lean_object* v_h_2164_, lean_object* v_interactive_2165_){
_start:
{
uint8_t v_t_boxed_2166_; lean_object* v_res_2167_; 
v_t_boxed_2166_ = lean_unbox(v_t_2163_);
v_res_2167_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim(v_motive_2162_, v_t_boxed_2166_, v_h_2164_, v_interactive_2165_);
lean_dec(v_interactive_2165_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(lean_object* v_ignore_2168_){
_start:
{
lean_inc(v_ignore_2168_);
return v_ignore_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg___boxed(lean_object* v_ignore_2169_){
_start:
{
lean_object* v_res_2170_; 
v_res_2170_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(v_ignore_2169_);
lean_dec(v_ignore_2169_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim(lean_object* v_motive_2171_, uint8_t v_t_2172_, lean_object* v_h_2173_, lean_object* v_ignore_2174_){
_start:
{
lean_inc(v_ignore_2174_);
return v_ignore_2174_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___boxed(lean_object* v_motive_2175_, lean_object* v_t_2176_, lean_object* v_h_2177_, lean_object* v_ignore_2178_){
_start:
{
uint8_t v_t_boxed_2179_; lean_object* v_res_2180_; 
v_t_boxed_2179_ = lean_unbox(v_t_2176_);
v_res_2180_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim(v_motive_2175_, v_t_boxed_2179_, v_h_2177_, v_ignore_2178_);
lean_dec(v_ignore_2178_);
return v_res_2180_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved_default(void){
_start:
{
uint8_t v___x_2181_; 
v___x_2181_ = 0;
return v___x_2181_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved(void){
_start:
{
uint8_t v___x_2182_; 
v___x_2182_ = 0;
return v___x_2182_;
}
}
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instBEqOnUnresolved_beq(uint8_t v_x_2183_, uint8_t v_y_2184_){
_start:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; 
v___x_2185_ = lean_box(v_x_2183_);
v___x_2186_ = lean_obj_tag_nat(v___x_2185_);
lean_dec(v___x_2185_);
v___x_2187_ = lean_box(v_y_2184_);
v___x_2188_ = lean_obj_tag_nat(v___x_2187_);
lean_dec(v___x_2187_);
v___x_2189_ = lean_nat_dec_eq(v___x_2186_, v___x_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved_beq___boxed(lean_object* v_x_2190_, lean_object* v_y_2191_){
_start:
{
uint8_t v_x_24__boxed_2192_; uint8_t v_y_25__boxed_2193_; uint8_t v_res_2194_; lean_object* v_r_2195_; 
v_x_24__boxed_2192_ = lean_unbox(v_x_2190_);
v_y_25__boxed_2193_ = lean_unbox(v_y_2191_);
v_res_2194_ = l_Lean_CollectAxioms_instBEqOnUnresolved_beq(v_x_24__boxed_2192_, v_y_25__boxed_2193_);
v_r_2195_ = lean_box(v_res_2194_);
return v_r_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object* v_it_2198_, lean_object* v_acc_2199_, lean_object* v_recur_2200_){
_start:
{
lean_object* v_array_2201_; lean_object* v_start_2202_; lean_object* v_stop_2203_; lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2216_; 
v_array_2201_ = lean_ctor_get(v_it_2198_, 0);
v_start_2202_ = lean_ctor_get(v_it_2198_, 1);
v_stop_2203_ = lean_ctor_get(v_it_2198_, 2);
v_isSharedCheck_2216_ = !lean_is_exclusive(v_it_2198_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2205_ = v_it_2198_;
v_isShared_2206_ = v_isSharedCheck_2216_;
goto v_resetjp_2204_;
}
else
{
lean_inc(v_stop_2203_);
lean_inc(v_start_2202_);
lean_inc(v_array_2201_);
lean_dec(v_it_2198_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2216_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
uint8_t v___x_2207_; 
v___x_2207_ = lean_nat_dec_lt(v_start_2202_, v_stop_2203_);
if (v___x_2207_ == 0)
{
lean_del_object(v___x_2205_);
lean_dec(v_stop_2203_);
lean_dec(v_start_2202_);
lean_dec_ref(v_array_2201_);
lean_dec_ref(v_recur_2200_);
return v_acc_2199_;
}
else
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2211_; 
v___x_2208_ = lean_unsigned_to_nat(1u);
v___x_2209_ = lean_nat_add(v_start_2202_, v___x_2208_);
lean_inc_ref(v_array_2201_);
if (v_isShared_2206_ == 0)
{
lean_ctor_set(v___x_2205_, 1, v___x_2209_);
v___x_2211_ = v___x_2205_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v_array_2201_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v___x_2209_);
lean_ctor_set(v_reuseFailAlloc_2215_, 2, v_stop_2203_);
v___x_2211_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2212_ = lean_array_fget(v_array_2201_, v_start_2202_);
lean_dec(v_start_2202_);
lean_dec_ref(v_array_2201_);
v___x_2213_ = lean_array_push(v_acc_2199_, v___x_2212_);
v___x_2214_ = lean_apply_3(v_recur_2200_, v___x_2211_, v___x_2213_, lean_box(0));
return v___x_2214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object* v_l_2217_, lean_object* v_k_2218_, lean_object* v_x_2219_){
_start:
{
lean_object* v___x_2220_; 
v___x_2220_ = lean_array_push(v_l_2217_, v_k_2218_);
return v___x_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_collectAxioms___redArg___lam__2(lean_object* v_e_2222_){
_start:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v_tag_2228_; 
v___x_2224_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__2___closed__0));
v___x_2225_ = lean_io_error_to_string(v_e_2222_);
v___x_2226_ = lean_string_append(v___x_2224_, v___x_2225_);
lean_dec_ref(v___x_2225_);
v___x_2227_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2226_);
v_tag_2228_ = 1;
struct lean_results_1 _res = {v___x_2227_, v_tag_2228_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2___boxed(lean_object* v_e_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l_Lean_collectAxioms___redArg___lam__2(v_e_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object* v_toPure_2232_, lean_object* v___f_2233_, lean_object* v___f_2234_, lean_object* v_axioms_2235_, lean_object* v___f_2236_, lean_object* v_resolved_2237_){
_start:
{
lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___y_2263_; lean_object* v___y_2264_; lean_object* v___y_2275_; lean_object* v___y_2278_; lean_object* v___x_2294_; lean_object* v___f_2295_; lean_object* v___f_2296_; lean_object* v___f_2297_; lean_object* v___f_2298_; lean_object* v___f_2299_; lean_object* v___f_2300_; lean_object* v___f_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2260_ = l_Lean_NameSet_empty;
v___x_2261_ = lean_unsigned_to_nat(0u);
v___x_2294_ = lean_array_get_size(v_axioms_2235_);
v___f_2295_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2296_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2297_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2298_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2299_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2300_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2301_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___f_2295_);
lean_ctor_set(v___x_2302_, 1, v___f_2296_);
v___x_2303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2302_);
lean_ctor_set(v___x_2303_, 1, v___f_2297_);
lean_ctor_set(v___x_2303_, 2, v___f_2298_);
lean_ctor_set(v___x_2303_, 3, v___f_2299_);
lean_ctor_set(v___x_2303_, 4, v___f_2300_);
v___x_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2304_, 0, v___x_2303_);
lean_ctor_set(v___x_2304_, 1, v___f_2301_);
v___x_2305_ = lean_nat_dec_lt(v___x_2261_, v___x_2294_);
if (v___x_2305_ == 0)
{
lean_dec_ref_known(v___x_2304_, 2);
lean_dec_ref(v___f_2236_);
lean_dec_ref(v_axioms_2235_);
v___y_2278_ = v___x_2260_;
goto v___jp_2277_;
}
else
{
size_t v___x_2306_; size_t v___x_2307_; lean_object* v___x_2308_; 
v___x_2306_ = ((size_t)0ULL);
v___x_2307_ = lean_usize_of_nat(v___x_2294_);
v___x_2308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2304_, v___f_2236_, v_axioms_2235_, v___x_2306_, v___x_2307_, v___x_2260_);
v___y_2278_ = v___x_2308_;
goto v___jp_2277_;
}
v___jp_2238_:
{
size_t v___x_2244_; lean_object* v___x_2245_; uint8_t v___x_2246_; 
v___x_2244_ = lean_usize_of_nat(v___y_2239_);
v___x_2245_ = lean_usize_to_nat(v___x_2244_);
v___x_2246_ = lean_nat_dec_eq(v___x_2245_, v___y_2239_);
lean_dec(v___x_2245_);
if (v___x_2246_ == 0)
{
lean_object* v___x_2247_; lean_object* v___x_2248_; 
lean_inc_ref(v___y_2240_);
v___x_2247_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2240_, v___y_2239_, v___y_2241_, v___y_2242_, v___y_2243_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2243_);
lean_dec(v___y_2239_);
v___x_2248_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2247_);
return v___x_2248_;
}
else
{
size_t v_lo_2249_; size_t v_hi_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v_lo_2249_ = lean_usize_of_nat(v___y_2242_);
lean_dec(v___y_2242_);
v_hi_2250_ = lean_usize_of_nat(v___y_2243_);
lean_dec(v___y_2243_);
lean_inc_ref(v___y_2240_);
v___x_2251_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___y_2240_, v___y_2239_, v___y_2241_, v_lo_2249_, v_hi_2250_, v_lo_2249_, v_lo_2249_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2239_);
v___x_2252_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2251_);
return v___x_2252_;
}
}
v___jp_2253_:
{
uint8_t v___x_2259_; 
v___x_2259_ = lean_nat_dec_le(v___y_2258_, v___y_2256_);
if (v___x_2259_ == 0)
{
lean_dec(v___y_2256_);
lean_inc(v___y_2258_);
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2257_;
v___y_2242_ = v___y_2258_;
v___y_2243_ = v___y_2258_;
goto v___jp_2238_;
}
else
{
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2257_;
v___y_2242_ = v___y_2258_;
v___y_2243_ = v___y_2256_;
goto v___jp_2238_;
}
}
v___jp_2262_:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2265_ = lean_mk_empty_array_with_capacity(v___y_2264_);
lean_dec(v___y_2264_);
v___x_2266_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2233_, v___x_2265_, v___y_2263_);
v___x_2267_ = lean_array_get_size(v___x_2266_);
v___x_2268_ = lean_nat_dec_eq(v___x_2267_, v___x_2261_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; uint8_t v___x_2272_; 
v___x_2269_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0));
v___x_2270_ = lean_unsigned_to_nat(1u);
v___x_2271_ = lean_nat_sub(v___x_2267_, v___x_2270_);
v___x_2272_ = lean_nat_dec_le(v___x_2261_, v___x_2271_);
if (v___x_2272_ == 0)
{
lean_inc(v___x_2271_);
v___y_2254_ = v___x_2267_;
v___y_2255_ = v___x_2269_;
v___y_2256_ = v___x_2271_;
v___y_2257_ = v___x_2266_;
v___y_2258_ = v___x_2271_;
goto v___jp_2253_;
}
else
{
v___y_2254_ = v___x_2267_;
v___y_2255_ = v___x_2269_;
v___y_2256_ = v___x_2271_;
v___y_2257_ = v___x_2266_;
v___y_2258_ = v___x_2261_;
goto v___jp_2253_;
}
}
else
{
lean_object* v___x_2273_; 
v___x_2273_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2266_);
return v___x_2273_;
}
}
v___jp_2274_:
{
if (!lean_is_scalar(v___y_2275_))
{
lean_object* v_size_2276_; 
v_size_2276_ = lean_ctor_get(v___y_2275_, 0);
lean_inc(v_size_2276_);
v___y_2263_ = v___y_2275_;
v___y_2264_ = v_size_2276_;
goto v___jp_2262_;
}
else
{
v___y_2263_ = v___y_2275_;
v___y_2264_ = v___x_2261_;
goto v___jp_2262_;
}
}
v___jp_2277_:
{
lean_object* v___x_2279_; lean_object* v___f_2280_; lean_object* v___f_2281_; lean_object* v___f_2282_; lean_object* v___f_2283_; lean_object* v___f_2284_; lean_object* v___f_2285_; lean_object* v___f_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2279_ = lean_array_get_size(v_resolved_2237_);
v___f_2280_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2281_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2282_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2283_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2284_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2285_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2286_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2287_, 0, v___f_2280_);
lean_ctor_set(v___x_2287_, 1, v___f_2281_);
v___x_2288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2288_, 0, v___x_2287_);
lean_ctor_set(v___x_2288_, 1, v___f_2282_);
lean_ctor_set(v___x_2288_, 2, v___f_2283_);
lean_ctor_set(v___x_2288_, 3, v___f_2284_);
lean_ctor_set(v___x_2288_, 4, v___f_2285_);
v___x_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2288_);
lean_ctor_set(v___x_2289_, 1, v___f_2286_);
v___x_2290_ = lean_nat_dec_lt(v___x_2261_, v___x_2279_);
if (v___x_2290_ == 0)
{
lean_dec_ref_known(v___x_2289_, 2);
lean_dec_ref(v_resolved_2237_);
lean_dec_ref(v___f_2234_);
v___y_2275_ = v___y_2278_;
goto v___jp_2274_;
}
else
{
size_t v___x_2291_; size_t v___x_2292_; lean_object* v___x_2293_; 
v___x_2291_ = ((size_t)0ULL);
v___x_2292_ = lean_usize_of_nat(v___x_2279_);
v___x_2293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2289_, v___f_2234_, v_resolved_2237_, v___x_2291_, v___x_2292_, v___y_2278_);
v___y_2275_ = v___x_2293_;
goto v___jp_2274_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object* v___x_2309_, lean_object* v_env_2310_, lean_object* v_fileName_2311_, lean_object* v_unresolved_2312_, lean_object* v___f_2313_, lean_object* v_inst_2314_, lean_object* v_toBind_2315_, lean_object* v___f_2316_, lean_object* v_____do__lift_2317_){
_start:
{
lean_object* v___x_2318_; lean_object* v_inServer_2319_; lean_object* v___x_2320_; lean_object* v_this_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2318_ = l_Lean_Elab_inServer;
v_inServer_2319_ = l_Lean_Option_get___redArg(v___x_2309_, v_____do__lift_2317_, v___x_2318_);
v___x_2320_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed), 5, 4);
lean_closure_set(v___x_2320_, 0, v_env_2310_);
lean_closure_set(v___x_2320_, 1, v_fileName_2311_);
lean_closure_set(v___x_2320_, 2, v_inServer_2319_);
lean_closure_set(v___x_2320_, 3, v_unresolved_2312_);
v_this_2321_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_2321_, 0, lean_box(0));
lean_closure_set(v_this_2321_, 1, lean_box(0));
lean_closure_set(v_this_2321_, 2, v___x_2320_);
lean_closure_set(v_this_2321_, 3, v___f_2313_);
v___x_2322_ = lean_apply_2(v_inst_2314_, lean_box(0), v_this_2321_);
v___x_2323_ = lean_apply_4(v_toBind_2315_, lean_box(0), lean_box(0), v___x_2322_, v___f_2316_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4___boxed(lean_object* v___x_2324_, lean_object* v_env_2325_, lean_object* v_fileName_2326_, lean_object* v_unresolved_2327_, lean_object* v___f_2328_, lean_object* v_inst_2329_, lean_object* v_toBind_2330_, lean_object* v___f_2331_, lean_object* v_____do__lift_2332_){
_start:
{
lean_object* v_res_2333_; 
v_res_2333_ = l_Lean_collectAxioms___redArg___lam__4(v___x_2324_, v_env_2325_, v_fileName_2326_, v_unresolved_2327_, v___f_2328_, v_inst_2329_, v_toBind_2330_, v___f_2331_, v_____do__lift_2332_);
lean_dec_ref(v_____do__lift_2332_);
return v_res_2333_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object* v_inst_2334_, lean_object* v___x_2335_, lean_object* v_env_2336_, lean_object* v_unresolved_2337_, lean_object* v___f_2338_, lean_object* v_inst_2339_, lean_object* v_toBind_2340_, lean_object* v___f_2341_, lean_object* v_fileName_2342_){
_start:
{
lean_object* v_getOptions_2343_; lean_object* v___f_2344_; lean_object* v___x_2345_; 
v_getOptions_2343_ = lean_ctor_get(v_inst_2334_, 0);
lean_inc(v_getOptions_2343_);
lean_dec_ref(v_inst_2334_);
lean_inc(v_toBind_2340_);
v___f_2344_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_2344_, 0, v___x_2335_);
lean_closure_set(v___f_2344_, 1, v_env_2336_);
lean_closure_set(v___f_2344_, 2, v_fileName_2342_);
lean_closure_set(v___f_2344_, 3, v_unresolved_2337_);
lean_closure_set(v___f_2344_, 4, v___f_2338_);
lean_closure_set(v___f_2344_, 5, v_inst_2339_);
lean_closure_set(v___f_2344_, 6, v_toBind_2340_);
lean_closure_set(v___f_2344_, 7, v___f_2341_);
v___x_2345_ = lean_apply_4(v_toBind_2340_, lean_box(0), lean_box(0), v_getOptions_2343_, v___f_2344_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object* v_inst_2346_, lean_object* v_inst_2347_, lean_object* v___x_2348_, lean_object* v_unresolved_2349_, lean_object* v___f_2350_, lean_object* v_inst_2351_, lean_object* v_toBind_2352_, lean_object* v___f_2353_, lean_object* v_env_2354_){
_start:
{
lean_object* v_getFileName_2355_; lean_object* v___f_2356_; lean_object* v___x_2357_; 
v_getFileName_2355_ = lean_ctor_get(v_inst_2346_, 2);
lean_inc(v_getFileName_2355_);
lean_dec_ref(v_inst_2346_);
lean_inc(v_toBind_2352_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2356_, 0, v_inst_2347_);
lean_closure_set(v___f_2356_, 1, v___x_2348_);
lean_closure_set(v___f_2356_, 2, v_env_2354_);
lean_closure_set(v___f_2356_, 3, v_unresolved_2349_);
lean_closure_set(v___f_2356_, 4, v___f_2350_);
lean_closure_set(v___f_2356_, 5, v_inst_2351_);
lean_closure_set(v___f_2356_, 6, v_toBind_2352_);
lean_closure_set(v___f_2356_, 7, v___f_2353_);
v___x_2357_ = lean_apply_4(v_toBind_2352_, lean_box(0), lean_box(0), v_getFileName_2355_, v___f_2356_);
return v___x_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__7(lean_object* v_inst_2358_, lean_object* v_toBind_2359_, lean_object* v___f_2360_, lean_object* v_____r_2361_){
_start:
{
lean_object* v_getEnv_2362_; lean_object* v___x_2363_; 
v_getEnv_2362_ = lean_ctor_get(v_inst_2358_, 0);
lean_inc(v_getEnv_2362_);
lean_dec_ref(v_inst_2358_);
v___x_2363_ = lean_apply_4(v_toBind_2359_, lean_box(0), lean_box(0), v_getEnv_2362_, v___f_2360_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__8(lean_object* v___f_2364_, lean_object* v_____r_2365_){
_start:
{
lean_object* v___x_2366_; 
v___x_2366_ = lean_apply_1(v___f_2364_, v_____r_2365_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9(lean_object* v_toPure_2372_, lean_object* v___f_2373_, lean_object* v___f_2374_, lean_object* v___f_2375_, lean_object* v_inst_2376_, lean_object* v_inst_2377_, lean_object* v___x_2378_, lean_object* v___f_2379_, lean_object* v_inst_2380_, lean_object* v_toBind_2381_, lean_object* v_inst_2382_, uint8_t v_onUnresolved_2383_, lean_object* v___f_2384_, lean_object* v_constName_2385_, lean_object* v___f_2386_, lean_object* v_____x_2387_){
_start:
{
lean_object* v_axioms_2388_; lean_object* v_unresolved_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v_axioms_2388_ = lean_ctor_get(v_____x_2387_, 0);
lean_inc_ref(v_axioms_2388_);
v_unresolved_2389_ = lean_ctor_get(v_____x_2387_, 1);
lean_inc_ref(v_unresolved_2389_);
lean_dec_ref(v_____x_2387_);
v___x_2390_ = lean_array_get_size(v_unresolved_2389_);
v___x_2391_ = lean_unsigned_to_nat(0u);
v___x_2392_ = lean_nat_dec_eq(v___x_2390_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_object* v___f_2393_; lean_object* v___f_2394_; lean_object* v___f_2395_; 
lean_inc_ref(v_axioms_2388_);
lean_inc(v_toPure_2372_);
v___f_2393_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__3), 6, 5);
lean_closure_set(v___f_2393_, 0, v_toPure_2372_);
lean_closure_set(v___f_2393_, 1, v___f_2373_);
lean_closure_set(v___f_2393_, 2, v___f_2374_);
lean_closure_set(v___f_2393_, 3, v_axioms_2388_);
lean_closure_set(v___f_2393_, 4, v___f_2375_);
lean_inc_n(v_toBind_2381_, 2);
lean_inc(v_inst_2380_);
lean_inc_ref(v_unresolved_2389_);
v___f_2394_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__6), 9, 8);
lean_closure_set(v___f_2394_, 0, v_inst_2376_);
lean_closure_set(v___f_2394_, 1, v_inst_2377_);
lean_closure_set(v___f_2394_, 2, v___x_2378_);
lean_closure_set(v___f_2394_, 3, v_unresolved_2389_);
lean_closure_set(v___f_2394_, 4, v___f_2379_);
lean_closure_set(v___f_2394_, 5, v_inst_2380_);
lean_closure_set(v___f_2394_, 6, v_toBind_2381_);
lean_closure_set(v___f_2394_, 7, v___f_2393_);
lean_inc_ref(v___f_2394_);
lean_inc_ref(v_inst_2382_);
v___f_2395_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__7), 4, 3);
lean_closure_set(v___f_2395_, 0, v_inst_2382_);
lean_closure_set(v___f_2395_, 1, v_toBind_2381_);
lean_closure_set(v___f_2395_, 2, v___f_2394_);
switch(v_onUnresolved_2383_)
{
case 0:
{
lean_object* v___f_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v_shown_2401_; lean_object* v___y_2403_; uint8_t v___x_2419_; 
lean_dec_ref(v___f_2394_);
lean_dec_ref(v_axioms_2388_);
lean_dec_ref(v_inst_2382_);
lean_dec(v_toPure_2372_);
v___f_2396_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__8), 2, 1);
lean_closure_set(v___f_2396_, 0, v___f_2395_);
v___x_2397_ = lean_unsigned_to_nat(5u);
v___x_2398_ = l_Array_toSubarray___redArg(v_unresolved_2389_, v___x_2391_, v___x_2397_);
v___x_2399_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2400_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_2384_, v___x_2398_, v___x_2399_);
v_shown_2401_ = lean_array_to_list(v___x_2400_);
v___x_2419_ = lean_nat_dec_lt(v___x_2397_, v___x_2390_);
if (v___x_2419_ == 0)
{
lean_object* v___x_2420_; 
v___x_2420_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_2403_ = v___x_2420_;
goto v___jp_2402_;
}
else
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; 
v___x_2421_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__3));
v___x_2422_ = lean_nat_sub(v___x_2390_, v___x_2397_);
v___x_2423_ = l_Nat_reprFast(v___x_2422_);
lean_dec(v___x_2422_);
v___x_2424_ = lean_string_append(v___x_2421_, v___x_2423_);
lean_dec_ref(v___x_2423_);
v___x_2425_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__4));
v___x_2426_ = lean_string_append(v___x_2424_, v___x_2425_);
v___y_2403_ = v___x_2426_;
goto v___jp_2402_;
}
v___jp_2402_:
{
lean_object* v___x_2404_; uint8_t v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2404_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__0));
v___x_2405_ = 1;
v___x_2406_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_2385_, v___x_2405_);
v___x_2407_ = lean_string_append(v___x_2404_, v___x_2406_);
lean_dec_ref(v___x_2406_);
v___x_2408_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__1));
v___x_2409_ = lean_string_append(v___x_2407_, v___x_2408_);
v___x_2410_ = l_List_toString___redArg(v___f_2386_, v_shown_2401_);
v___x_2411_ = lean_string_append(v___x_2409_, v___x_2410_);
lean_dec_ref(v___x_2410_);
v___x_2412_ = lean_string_append(v___x_2411_, v___y_2403_);
lean_dec_ref(v___y_2403_);
v___x_2413_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__2));
v___x_2414_ = lean_string_append(v___x_2412_, v___x_2413_);
v___x_2415_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
v___x_2416_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_2416_, 0, lean_box(0));
lean_closure_set(v___x_2416_, 1, lean_box(0));
lean_closure_set(v___x_2416_, 2, v___x_2415_);
v___x_2417_ = lean_apply_2(v_inst_2380_, lean_box(0), v___x_2416_);
v___x_2418_ = lean_apply_4(v_toBind_2381_, lean_box(0), lean_box(0), v___x_2417_, v___f_2396_);
return v___x_2418_;
}
}
case 1:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; 
lean_dec_ref(v___f_2395_);
lean_dec_ref(v_unresolved_2389_);
lean_dec_ref(v_axioms_2388_);
lean_dec_ref(v___f_2386_);
lean_dec(v_constName_2385_);
lean_dec_ref(v___f_2384_);
lean_dec(v_inst_2380_);
lean_dec(v_toPure_2372_);
v___x_2427_ = lean_box(0);
v___x_2428_ = l_Lean_collectAxioms___redArg___lam__7(v_inst_2382_, v_toBind_2381_, v___f_2394_, v___x_2427_);
return v___x_2428_;
}
case 2:
{
lean_object* v___x_2429_; 
lean_dec_ref(v___f_2395_);
lean_dec_ref(v___f_2394_);
lean_dec_ref(v_unresolved_2389_);
lean_dec_ref(v___f_2386_);
lean_dec(v_constName_2385_);
lean_dec_ref(v___f_2384_);
lean_dec_ref(v_inst_2382_);
lean_dec(v_toBind_2381_);
lean_dec(v_inst_2380_);
v___x_2429_ = lean_apply_2(v_toPure_2372_, lean_box(0), v_axioms_2388_);
return v___x_2429_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2430_; 
lean_dec_ref(v_unresolved_2389_);
lean_dec_ref(v___f_2386_);
lean_dec(v_constName_2385_);
lean_dec_ref(v___f_2384_);
lean_dec_ref(v_inst_2382_);
lean_dec(v_toBind_2381_);
lean_dec(v_inst_2380_);
lean_dec_ref(v___f_2379_);
lean_dec_ref(v___x_2378_);
lean_dec_ref(v_inst_2377_);
lean_dec_ref(v_inst_2376_);
lean_dec_ref(v___f_2375_);
lean_dec_ref(v___f_2374_);
lean_dec_ref(v___f_2373_);
v___x_2430_ = lean_apply_2(v_toPure_2372_, lean_box(0), v_axioms_2388_);
return v___x_2430_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9___boxed(lean_object* v_toPure_2431_, lean_object* v___f_2432_, lean_object* v___f_2433_, lean_object* v___f_2434_, lean_object* v_inst_2435_, lean_object* v_inst_2436_, lean_object* v___x_2437_, lean_object* v___f_2438_, lean_object* v_inst_2439_, lean_object* v_toBind_2440_, lean_object* v_inst_2441_, lean_object* v_onUnresolved_2442_, lean_object* v___f_2443_, lean_object* v_constName_2444_, lean_object* v___f_2445_, lean_object* v_____x_2446_){
_start:
{
uint8_t v_onUnresolved_boxed_2447_; lean_object* v_res_2448_; 
v_onUnresolved_boxed_2447_ = lean_unbox(v_onUnresolved_2442_);
v_res_2448_ = l_Lean_collectAxioms___redArg___lam__9(v_toPure_2431_, v___f_2432_, v___f_2433_, v___f_2434_, v_inst_2435_, v_inst_2436_, v___x_2437_, v___f_2438_, v_inst_2439_, v_toBind_2440_, v_inst_2441_, v_onUnresolved_boxed_2447_, v___f_2443_, v_constName_2444_, v___f_2445_, v_____x_2446_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object* v_inst_2454_, lean_object* v_inst_2455_, lean_object* v_inst_2456_, lean_object* v_inst_2457_, lean_object* v_inst_2458_, lean_object* v_constName_2459_, uint8_t v_onUnresolved_2460_){
_start:
{
lean_object* v___x_2461_; lean_object* v_toApplicative_2462_; lean_object* v_toBind_2463_; lean_object* v_toPure_2464_; lean_object* v___f_2465_; lean_object* v___f_2466_; lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___f_2469_; uint8_t v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___f_2473_; lean_object* v___x_2474_; 
v___x_2461_ = l_Lean_KVMap_instValueBool;
v_toApplicative_2462_ = lean_ctor_get(v_inst_2454_, 0);
v_toBind_2463_ = lean_ctor_get(v_inst_2454_, 1);
lean_inc_n(v_toBind_2463_, 2);
v_toPure_2464_ = lean_ctor_get(v_toApplicative_2462_, 1);
lean_inc(v_toPure_2464_);
v___f_2465_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__0));
v___f_2466_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__1));
v___f_2467_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__2));
v___f_2468_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__3));
v___f_2469_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__4));
v___x_2470_ = 0;
lean_inc(v_constName_2459_);
lean_inc_ref(v_inst_2455_);
v___x_2471_ = l_Lean_collectAxiomsCore___redArg(v_inst_2454_, v_inst_2455_, v_constName_2459_, v___x_2470_);
v___x_2472_ = lean_box(v_onUnresolved_2460_);
v___f_2473_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__9___boxed), 16, 15);
lean_closure_set(v___f_2473_, 0, v_toPure_2464_);
lean_closure_set(v___f_2473_, 1, v___f_2466_);
lean_closure_set(v___f_2473_, 2, v___f_2467_);
lean_closure_set(v___f_2473_, 3, v___f_2467_);
lean_closure_set(v___f_2473_, 4, v_inst_2456_);
lean_closure_set(v___f_2473_, 5, v_inst_2457_);
lean_closure_set(v___f_2473_, 6, v___x_2461_);
lean_closure_set(v___f_2473_, 7, v___f_2468_);
lean_closure_set(v___f_2473_, 8, v_inst_2458_);
lean_closure_set(v___f_2473_, 9, v_toBind_2463_);
lean_closure_set(v___f_2473_, 10, v_inst_2455_);
lean_closure_set(v___f_2473_, 11, v___x_2472_);
lean_closure_set(v___f_2473_, 12, v___f_2465_);
lean_closure_set(v___f_2473_, 13, v_constName_2459_);
lean_closure_set(v___f_2473_, 14, v___f_2469_);
v___x_2474_ = lean_apply_4(v_toBind_2463_, lean_box(0), lean_box(0), v___x_2471_, v___f_2473_);
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___boxed(lean_object* v_inst_2475_, lean_object* v_inst_2476_, lean_object* v_inst_2477_, lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v_constName_2480_, lean_object* v_onUnresolved_2481_){
_start:
{
uint8_t v_onUnresolved_boxed_2482_; lean_object* v_res_2483_; 
v_onUnresolved_boxed_2482_ = lean_unbox(v_onUnresolved_2481_);
v_res_2483_ = l_Lean_collectAxioms___redArg(v_inst_2475_, v_inst_2476_, v_inst_2477_, v_inst_2478_, v_inst_2479_, v_constName_2480_, v_onUnresolved_boxed_2482_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object* v_m_2484_, lean_object* v_inst_2485_, lean_object* v_inst_2486_, lean_object* v_inst_2487_, lean_object* v_inst_2488_, lean_object* v_inst_2489_, lean_object* v_constName_2490_, uint8_t v_onUnresolved_2491_){
_start:
{
lean_object* v___x_2492_; 
v___x_2492_ = l_Lean_collectAxioms___redArg(v_inst_2485_, v_inst_2486_, v_inst_2487_, v_inst_2488_, v_inst_2489_, v_constName_2490_, v_onUnresolved_2491_);
return v___x_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___boxed(lean_object* v_m_2493_, lean_object* v_inst_2494_, lean_object* v_inst_2495_, lean_object* v_inst_2496_, lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_constName_2499_, lean_object* v_onUnresolved_2500_){
_start:
{
uint8_t v_onUnresolved_boxed_2501_; lean_object* v_res_2502_; 
v_onUnresolved_boxed_2501_ = lean_unbox(v_onUnresolved_2500_);
v_res_2502_ = l_Lean_collectAxioms(v_m_2493_, v_inst_2494_, v_inst_2495_, v_inst_2496_, v_inst_2497_, v_inst_2498_, v_constName_2499_, v_onUnresolved_boxed_2501_);
return v_res_2502_;
}
}
lean_object* runtime_initialize_Lean_MonadEnv(uint8_t builtin);
lean_object* runtime_initialize_Lean_OriginalConstKind(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Path(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_CollectAxioms(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef);
lean_dec_ref(res);
l_Lean_CollectAxioms_instInhabitedOnUnresolved_default = _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved_default();
l_Lean_CollectAxioms_instInhabitedOnUnresolved = _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_CollectAxioms(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_MonadEnv(uint8_t builtin);
lean_object* initialize_Lean_OriginalConstKind(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* initialize_Lean_Util_Path(uint8_t builtin);
lean_object* initialize_Lean_Data_Json(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_CollectAxioms(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectAxioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_CollectAxioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_CollectAxioms(builtin);
}
#ifdef __cplusplus
}
#endif
